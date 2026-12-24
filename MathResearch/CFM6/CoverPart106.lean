module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 19) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 35) false)
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (29 / 64) false)))
          (Tree.witness (192 / 121) false))
        (Tree.witness (192 / 115) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 107) false)
            (Tree.witness (83 / 192) false))
          (Tree.witness (192 / 125) false))
        (Tree.witness (64 / 39) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (43 / 96) false))
            (Tree.witness (41 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 59) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-187 / 192) true)
                  (Tree.witness (192 / 49) true))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 23) true))))
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (73 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 121) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (83 / 192) false)
                  (Tree.witness (192 / 119) false))
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.witness (3 / 2) false)))))
          (Tree.witness (48 / 31) false)))))

private theorem cover4LRLRL : Exterior false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover4LRLRLTree (by decide +kernel)

private def cover4LRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.witness (96) true))
              (Tree.witness (48 / 29) false))
            (Tree.witness (32 / 19) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 32) false)
                (Tree.witness (-64) true))
              (Tree.witness (3 / 8) false))
            (Tree.witness (96 / 61) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96) true)
                    (Tree.split
                      (Tree.witness (13 / 192) true)
                      (Tree.witness (192 / 5) true)))
                  (Tree.split
                    (Tree.witness (96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96) true)
                        (Tree.witness (1 / 16) true))
                      (Tree.split
                        (Tree.witness (192) true)
                        (Tree.witness (19 / 48) false))))))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 19) false)
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.split
                    (Tree.witness (192 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192) true)
                        (Tree.witness (64 / 41) false))
                      (Tree.witness (192 / 125) false)))))
              (Tree.witness (96 / 59) false)))))
      (Tree.split
        (Tree.witness (192 / 7) true)
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (1 / 32) true)))
                (Tree.witness (192) true)))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (48) true)))))))
    (Tree.split
      (Tree.witness (32 / 21) false)
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 48) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (21 / 64) false)
                (Tree.witness (-1 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 3) false)
                (Tree.witness (96) true))
              (Tree.witness (192 / 131) false)))
          (Tree.split
            (Tree.witness (1 / 96) true)
            (Tree.witness (192 / 133) false))))))

private theorem cover4LRLRRLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4LRLRRLLLTree (by decide +kernel)

private def cover4LRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 59) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 109) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (12 / 7) false))
            (Tree.witness (192 / 115) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (32 / 19) false))
            (Tree.witness (192 / 119) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32) true)
              (Tree.witness (32 / 21) false))
            (Tree.witness (64 / 45) false)))))
    (Tree.witness (192 / 125) false))

private theorem cover4LRLRRLLR : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover4LRLRRLLRTree (by decide +kernel)


private theorem cover4LRLRRLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLRRLLL) (hr.symm ▸ cover4LRLRRLLR)

private def cover4LRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 96) true)
            (Tree.witness (64 / 43) false))
          (Tree.witness (13 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 12) false)
                (Tree.split
                  (Tree.witness (11 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 16) true)
                      (Tree.split
                        (Tree.witness (192 / 5) true)
                        (Tree.witness (5 / 96) true)))
                    (Tree.witness (5 / 96) true))))
              (Tree.witness (13 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (7 / 96) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32) true)
                        (Tree.witness (7 / 96) true))
                      (Tree.witness (192 / 133) false))
                    (Tree.split
                      (Tree.witness (13 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 127) false)
                          (Tree.witness (32) true))
                        (Tree.witness (1 / 16) true))))))
              (Tree.witness (192 / 127) false)))
          (Tree.split
            (Tree.witness (1 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.witness (13 / 192) true))
              (Tree.witness (1 / 16) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (0) true))
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (1 / 96) true)))
          (Tree.witness (1 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.witness (1 / 96) true))
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 48) true)
                  (Tree.split
                    (Tree.witness (64 / 47) false)
                    (Tree.witness (1 / 64) true)))
                (Tree.witness (96 / 5) true))))
          (Tree.split
            (Tree.witness (1 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 32) true)
                  (Tree.split
                    (Tree.witness (192 / 11) true)
                    (Tree.witness (5 / 192) true)))
                (Tree.witness (192 / 7) true))
              (Tree.witness (0) true))))))
    (Tree.split
      (Tree.witness (24 / 17) false)
      (Tree.witness (-1 / 192) true)))

private theorem cover4LRLRRLRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4LRLRRLRLTree (by decide +kernel)

private def cover4LRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 125) false)
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 41) false)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 131) false)
                          (Tree.split
                            (Tree.witness (5 / 96) true)
                            (Tree.split
                              (Tree.witness (64 / 5) true)
                              (Tree.witness (5 / 96) true))))
                        (Tree.witness (1 / 24) true))
                      (Tree.witness (192 / 133) false)))))
              (Tree.witness (192 / 125) false))
            (Tree.witness (3 / 2) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 5) true)
              (Tree.witness (192 / 121) false))
            (Tree.witness (32 / 21) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.witness (96 / 7) true)
                    (Tree.split
                      (Tree.witness (5 / 192) true)
                      (Tree.witness (96 / 67) false))))
                (Tree.witness (64 / 3) true))
              (Tree.witness (1 / 64) true))
            (Tree.witness (64 / 47) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16) true)
              (Tree.witness (192 / 143) false))
            (Tree.witness (96 / 77) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 5) true)
                    (Tree.split
                      (Tree.witness (1 / 32) true)
                      (Tree.witness (64 / 7) true)))
                  (Tree.split
                    (Tree.witness (12) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 5) true)
                        (Tree.witness (1 / 48) true))
                      (Tree.witness (96 / 11) true))))
                (Tree.witness (192 / 11) true))
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.split
                  (Tree.witness (1 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 19) true)
                    (Tree.witness (0) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.witness (32 / 3) true))
              (Tree.witness (96 / 67) false))))))
    (Tree.witness (24 / 17) false))

private theorem cover4LRLRRLRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover4LRLRRLRRTree (by decide +kernel)


private theorem cover4LRLRRLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLRRLRL) (hr.symm ▸ cover4LRLRRLRR)


private theorem cover4LRLRRL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRLRRLL) (hr.symm ▸ cover4LRLRRLR)

private def cover4LRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-13 / 24) true))
              (Tree.witness (67 / 192) false)))
          (Tree.split
            (Tree.witness (13 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192) true)
                        (Tree.witness (17 / 48) false))
                      (Tree.split
                        (Tree.witness (64) true)
                        (Tree.witness (23 / 64) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 5) true)
                        (Tree.witness (35 / 96) false))
                      (Tree.split
                        (Tree.witness (192 / 7) true)
                        (Tree.witness (71 / 192) false))))
                  (Tree.witness (73 / 192) false)))
              (Tree.witness (23 / 64) false))))
        (Tree.witness (35 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (67 / 192) false)
                    (Tree.split
                      (Tree.witness (23 / 64) false)
                      (Tree.witness (192 / 137) false)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (67 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 3) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (21 / 64) false))
            (Tree.witness (65 / 192) false)))
        (Tree.witness (-21 / 32) true))))

private theorem cover4LRLRRRLL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4LRLRRRLLTree (by decide +kernel)

private def cover4LRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.witness (-103 / 192) true))
              (Tree.witness (23 / 64) false))
            (Tree.witness (8 / 5) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 119) false)
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.witness (-13 / 24) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (73 / 192) false)
                          (Tree.witness (-13 / 24) true))
                        (Tree.witness (67 / 192) false))
                      (Tree.witness (192 / 133) false)))))
              (Tree.witness (64 / 41) false))
            (Tree.witness (32 / 21) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (71 / 192) false)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (71 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-35 / 64) true))
              (Tree.witness (11 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.witness (-53 / 96) true))
              (Tree.witness (192 / 127) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.witness (-55 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (4 / 3) false)))
                (Tree.witness (64 / 5) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (192 / 13) true))
              (Tree.witness (96 / 67) false))))
        (Tree.witness (-55 / 96) true)))
    (Tree.split
      (Tree.witness (96 / 65) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (55 / 192) false)
            (Tree.witness (32 / 21) false))
          (Tree.witness (32 / 23) false))
        (Tree.witness (19 / 64) false))))

private theorem cover4LRLRRRLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover4LRLRRRLRTree (by decide +kernel)


private theorem cover4LRLRRRL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLRRRLL) (hr.symm ▸ cover4LRLRRRLR)

private def cover4LRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (77 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (37 / 96) false)
                      (Tree.witness (64) true))
                    (Tree.witness (35 / 96) false))
                  (Tree.split
                    (Tree.witness (192 / 13) true)
                    (Tree.witness (71 / 192) false)))
                (Tree.split
                  (Tree.witness (13 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 64) false)
                      (Tree.witness (64 / 3) true))
                    (Tree.witness (71 / 192) false))))
              (Tree.witness (73 / 192) false)))
          (Tree.witness (23 / 64) false)))
      (Tree.split
        (Tree.witness (37 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (37 / 96) false)
                      (Tree.split
                        (Tree.witness (16) true)
                        (Tree.witness (37 / 96) false)))
                    (Tree.witness (13 / 192) true)))
                (Tree.witness (25 / 64) false))
              (Tree.witness (71 / 192) false)))
          (Tree.witness (23 / 64) false))))
    (Tree.witness (35 / 96) false))

private theorem cover4LRLRRRRLLL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover4LRLRRRRLLLTree (by decide +kernel)

private def cover4LRLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (5 / 192) true))
              (Tree.witness (192 / 11) true)))
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (-16 / 5) false)
                (Tree.witness (71 / 192) false)))))
        (Tree.witness (32) true))
      (Tree.split
        (Tree.witness (73 / 192) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 5) true)
          (Tree.split
            (Tree.witness (192 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 31) false)
                (Tree.witness (35 / 96) false))
              (Tree.split
                (Tree.witness (-64 / 21) false)
                (Tree.split
                  (Tree.witness (17 / 48) false)
                  (Tree.witness (96 / 5) true))))))
        (Tree.witness (192 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (67 / 192) false)
                  (Tree.witness (24) true))
                (Tree.witness (1 / 3) false)))
            (Tree.witness (7 / 192) true))
          (Tree.witness (65 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.witness (1 / 192) true)
              (Tree.witness (96 / 7) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (21 / 64) false))))))))

private theorem cover4LRLRRRRLLRLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover4LRLRRRRLLRLLTree (by decide +kernel)

private def cover4LRLRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (79 / 192) false)
              (Tree.split
                (Tree.witness (-16 / 5) false)
                (Tree.witness (1 / 32) true)))
            (Tree.witness (3 / 64) true)))
        (Tree.split
          (Tree.witness (96 / 5) true)
          (Tree.split
            (Tree.witness (16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 9) false)
                (Tree.witness (1 / 192) true))
              (Tree.split
                (Tree.witness (-64 / 19) false)
                (Tree.witness (1 / 192) true))))))
      (Tree.witness (1 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (1 / 48) true))
              (Tree.split
                (Tree.witness (-96 / 29) false)
                (Tree.witness (7 / 192) true)))
            (Tree.split
              (Tree.witness (1 / 32) true)
              (Tree.split
                (Tree.witness (-64 / 19) false)
                (Tree.witness (1 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 31) false)
                (Tree.witness (23 / 64) false))
              (Tree.split
                (Tree.witness (-64 / 21) false)
                (Tree.witness (71 / 192) false)))
            (Tree.split
              (Tree.witness (13 / 32) false)
              (Tree.split
                (Tree.witness (-96 / 31) false)
                (Tree.witness (23 / 64) false)))))
        (Tree.witness (192 / 13) true))
      (Tree.split
        (Tree.witness (71 / 192) false)
        (Tree.split
          (Tree.witness (-1 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) true)
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.witness (-1 / 192) true)))
            (Tree.witness (0) true))))))

private theorem cover4LRLRRRRLLRLR : Exterior false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover4LRLRRRRLLRLRTree (by decide +kernel)


private theorem cover4LRLRRRRLLRL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRLRRRRLLRLL) (hr.symm ▸ cover4LRLRRRRLLRLR)

private def cover4LRLRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (-192 / 61) false))
            (Tree.witness (-113 / 192) true))
          (Tree.witness (-113 / 192) true))
        (Tree.witness (1 / 3) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (73 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-24 / 7) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (67 / 192) false))
      (Tree.split
        (Tree.witness (-96 / 29) false)
        (Tree.witness (1 / 3) false))))

private theorem cover4LRLRRRRLLRR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover4LRLRRRRLLRRTree (by decide +kernel)


private theorem cover4LRLRRRRLLR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover4LRLRRRRLLRL) (hr.symm ▸ cover4LRLRRRRLLRR)


private theorem cover4LRLRRRRLL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLRRRRLLL) (hr.symm ▸ cover4LRLRRRRLLR)

private def cover4LRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (67 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.split
                (Tree.witness (-1 / 96) true)
                (Tree.witness (5 / 16) false)))
            (Tree.witness (5 / 16) false)))
        (Tree.witness (0) true))
      (Tree.witness (61 / 192) false)))

private theorem cover4LRLRRRRLR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4LRLRRRRLRTree (by decide +kernel)


private theorem cover4LRLRRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRLRRRRLL) (hr.symm ▸ cover4LRLRRRRLR)

private def cover4LRLRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 137) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (192 / 11) true))
                (Tree.witness (64 / 43) false))
              (Tree.witness (16 / 11) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (73 / 192) false)
                  (Tree.witness (-64 / 21) false))
                (Tree.witness (17 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (-16 / 5) false))
                (Tree.witness (192 / 127) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 31) false)
                (Tree.witness (17 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (-96 / 31) false))
                (Tree.witness (16 / 11) false))))))
      (Tree.witness (192 / 131) false))
    (Tree.witness (24 / 17) false))

private theorem cover4LRLRRRRRLLLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4LRLRRRRRLLLLTree (by decide +kernel)

private def cover4LRLRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.witness (25 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 23) false)
                  (Tree.witness (192 / 17) true))
                (Tree.witness (37 / 96) false))
              (Tree.witness (192 / 139) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 17) true)
                      (Tree.split
                        (Tree.witness (3 / 64) true)
                        (Tree.split
                          (Tree.witness (-192 / 61) false)
                          (Tree.witness (3 / 64) true))))
                    (Tree.witness (77 / 192) false)))
                (Tree.witness (71 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (-96 / 29) false)))
                (Tree.witness (16 / 11) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 48) false)
              (Tree.split
                (Tree.witness (-192 / 59) false)
                (Tree.witness (3 / 8) false)))
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.split
                (Tree.witness (-96 / 29) false)
                (Tree.witness (23 / 64) false))))))
      (Tree.witness (3 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.split
            (Tree.witness (96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (-96 / 29) false))
                (Tree.witness (64 / 45) false))
              (Tree.witness (192 / 139) false)))))
      (Tree.witness (64 / 43) false)))

private theorem cover4LRLRRRRRLLLR : Exterior false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4LRLRRRRRLLLRTree (by decide +kernel)


private theorem cover4LRLRRRRRLLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LRLRRRRRLLLL) (hr.symm ▸ cover4LRLRRRRRLLLR)

private def cover4LRLRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (73 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.split
                (Tree.witness (-3) false)
                (Tree.witness (11 / 32) false)))
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 65) false)
                (Tree.witness (11 / 32) false))))
          (Tree.witness (71 / 192) false)))
      (Tree.witness (67 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.witness (25 / 64) false)
              (Tree.witness (192 / 131) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (192 / 131) false))
              (Tree.witness (-13 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 61) false)
                (Tree.witness (64 / 45) false))
              (Tree.witness (64 / 47) false)))
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.split
              (Tree.witness (-96 / 29) false)
              (Tree.witness (-13 / 24) true)))))
      (Tree.witness (64 / 45) false)))

private theorem cover4LRLRRRRRLLRL : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4LRLRRRRRLLRLTree (by decide +kernel)

private def cover4LRLRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 8) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 64) false)
              (Tree.split
                (Tree.witness (-3) false)
                (Tree.witness (11 / 32) false)))
            (Tree.witness (3 / 8) false))
          (Tree.witness (23 / 64) false)))
      (Tree.witness (67 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 139) false)
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 96) false)
              (Tree.witness (192 / 137) false))
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (79 / 192) false)
                  (Tree.witness (-192 / 55) false))
                (Tree.witness (73 / 192) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 61) false)
                (Tree.witness (64 / 47) false))
              (Tree.witness (48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 5) false)
                (Tree.witness (35 / 96) false))
              (Tree.split
                (Tree.witness (-24 / 7) false)
                (Tree.witness (192 / 139) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 59) false)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.witness (96 / 73) false)))
            (Tree.witness (-192 / 53) false))))
      (Tree.split
        (Tree.witness (37 / 96) false)
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.witness (11 / 32) false)))))

private theorem cover4LRLRRRRRLLRR : Exterior false true true (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4LRLRRRRRLLRRTree (by decide +kernel)


private theorem cover4LRLRRRRRLLR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LRLRRRRRLLRL) (hr.symm ▸ cover4LRLRRRRRLLRR)


private theorem cover4LRLRRRRRLL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LRLRRRRRLLL) (hr.symm ▸ cover4LRLRRRRRLLR)

private def cover4LRLRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.split
            (Tree.split
              (Tree.witness (65 / 192) false)
              (Tree.witness (96 / 67) false))
            (Tree.split
              (Tree.witness (65 / 192) false)
              (Tree.witness (192 / 139) false))))
        (Tree.split
          (Tree.witness (32 / 3) true)
          (Tree.split
            (Tree.witness (192 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.witness (1 / 3) false))
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (96 / 73) false)))))))
    (Tree.split
      (Tree.witness (192 / 31) true)
      (Tree.witness (96 / 73) false)))

private theorem cover4LRLRRRRRLRLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover4LRLRRRRRLRLLTree (by decide +kernel)

private def cover4LRLRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 59) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 192) true)
                    (Tree.witness (3 / 8) false))
                  (Tree.witness (96 / 7) true)))
              (Tree.split
                (Tree.witness (-96 / 29) false)
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (192 / 17) true)))))
          (Tree.witness (-64 / 19) false))
        (Tree.witness (12) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.split
              (Tree.witness (1 / 96) true)
              (Tree.witness (32 / 23) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (65 / 192) false)
              (Tree.witness (64 / 49) false))
            (Tree.witness (23 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.witness (-1 / 96) true))
              (Tree.witness (192 / 23) true))
            (Tree.split
              (Tree.witness (-1 / 192) true)
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.witness (-1 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (21 / 64) false))
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.witness (16 / 13) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (67 / 192) false)
                  (Tree.witness (12) true))
                (Tree.witness (-1 / 192) true))
              (Tree.split
                (Tree.witness (-48 / 13) false)
                (Tree.split
                  (Tree.witness (21 / 64) false)
                  (Tree.split
                    (Tree.witness (0) true)
                    (Tree.witness (61 / 192) false)))))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 55) false)
                (Tree.witness (64 / 47) false))
              (Tree.witness (192 / 145) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 53) false)
              (Tree.witness (16 / 13) false))
            (Tree.witness (-4) false)))
        (Tree.witness (192 / 23) true))
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.witness (192 / 143) false)
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 17) false)
                (Tree.witness (192 / 145) false))
              (Tree.witness (96 / 73) false)))))))

private theorem cover4LRLRRRRRLRLR : Exterior false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover4LRLRRRRRLRLRTree (by decide +kernel)


private theorem cover4LRLRRRRRLRL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRLRRRRRLRLL) (hr.symm ▸ cover4LRLRRRRRLRLR)

private def cover4LRLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 29) false)
        (Tree.split
          (Tree.witness (61 / 192) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (-192 / 55) false))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (-32 / 9) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-29 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 59) false)
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 3) false)
                (Tree.split
                  (Tree.witness (-24 / 7) false)
                  (Tree.witness (29 / 96) false)))
              (Tree.split
                (Tree.witness (21 / 64) false)
                (Tree.witness (-48 / 13) false)))
            (Tree.witness (5 / 16) false))))
      (Tree.split
        (Tree.witness (-24 / 7) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 151) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 53) false)
                  (Tree.witness (59 / 192) false))
                (Tree.witness (4 / 3) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (59 / 192) false)))
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.split
                  (Tree.witness (-192 / 55) false)
                  (Tree.witness (59 / 192) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 49) false)
                (Tree.split
                  (Tree.witness (-192 / 53) false)
                  (Tree.witness (192 / 143) false)))
              (Tree.witness (-192 / 47) false))
            (Tree.witness (-192 / 53) false))))))

private theorem cover4LRLRRRRRLRR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover4LRLRRRRRLRRTree (by decide +kernel)


private theorem cover4LRLRRRRRLR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover4LRLRRRRRLRL) (hr.symm ▸ cover4LRLRRRRRLRR)


private theorem cover4LRLRRRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLRRRRRLL) (hr.symm ▸ cover4LRLRRRRRLR)

private def cover4LRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 131) false)
      (Tree.split
        (Tree.witness (23 / 64) false)
        (Tree.witness (17 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.split
                (Tree.witness (-1 / 96) true)
                (Tree.witness (59 / 192) false)))
            (Tree.witness (29 / 96) false))
          (Tree.witness (192 / 139) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.witness (96 / 77) false))
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.split
                (Tree.witness (48 / 37) false)
                (Tree.witness (9 / 32) false)))
            (Tree.witness (9 / 32) false))))))

private theorem cover4LRLRRRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4LRLRRRRRRTree (by decide +kernel)


private theorem cover4LRLRRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRLRRRRRL) (hr.symm ▸ cover4LRLRRRRRR)


private theorem cover4LRLRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLRRRRL) (hr.symm ▸ cover4LRLRRRRR)


private theorem cover4LRLRRR : Exterior false true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRLRRRL) (hr.symm ▸ cover4LRLRRRR)


private theorem cover4LRLRR : Exterior false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4LRLRRL) (hr.symm ▸ cover4LRLRRR)


private theorem cover4LRLR : Exterior false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLRL) (hr.symm ▸ cover4LRLRR)

public theorem cover4LRLR_checked : Exterior false true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover4LRLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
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
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 32) false)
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
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-59 / 96) true))))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true))))
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-59 / 96) true)))))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.witness (-59 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLRTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-59 / 96) true))
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-17 / 64) true)))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRLTree : Tree :=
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
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (139 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRRTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (29 / 192) false)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))))
          (Tree.witness (5 / 32) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRRTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRR
private def cover5RLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (-192 / 91) true)
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (11 / 64) false))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (17 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 15) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-109 / 192) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (31 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (31 / 192) false)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-24 / 13) true))
            (Tree.witness (31 / 192) false))
          (Tree.witness (1 / 6) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-64 / 31) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (11 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-125 / 192) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5RLRRL : Exterior false true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover5RLRRLTree (by decide +kernel)

public theorem cover5RLRRL_checked : Exterior false true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover5RLRRL
private def cover6RLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 64) false)
              (Tree.split
                (Tree.witness (21 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 23) true)
                  (Tree.witness (61 / 192) false))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (73 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (55 / 192) false))
                (Tree.witness (-71 / 192) true))))
          (Tree.witness (-64 / 59) true)))
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.witness (-192 / 161) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (-3 / 8) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (47 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 85) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-8 / 7) true)
              (Tree.witness (-65 / 192) true)))))
      (Tree.witness (-23 / 64) true)))

private theorem cover6RLLRLLL : Exterior false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover6RLLRLLLTree (by decide +kernel)

private def cover6RLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 31) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 91) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (-64 / 29) false))
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (-96 / 43) false))))
          (Tree.witness (-48 / 23) false))
        (Tree.witness (-16 / 15) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (-21 / 64) true)))
        (Tree.witness (-24 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.witness (-96 / 41) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 43) true)
              (Tree.witness (-25 / 64) true))
            (Tree.witness (-71 / 192) true))
          (Tree.witness (-192 / 173) true)))))

private theorem cover6RLLRLLRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover6RLLRLLRLTree (by decide +kernel)

private def cover6RLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 187) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (-192 / 91) false)
                      (Tree.witness (-35 / 96) true)))
                  (Tree.split
                    (Tree.witness (47 / 192) false)
                    (Tree.split
                      (Tree.witness (-24 / 11) false)
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.witness (-37 / 96) true))))))
              (Tree.witness (-73 / 192) true))
            (Tree.witness (-3 / 8) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (-24 / 11) false))
              (Tree.witness (-16 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.split
                      (Tree.witness (-192 / 89) false)
                      (Tree.witness (-25 / 64) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (17 / 96) false)
                        (Tree.witness (-19 / 48) true))
                      (Tree.witness (-19 / 48) true))
                    (Tree.split
                      (Tree.witness (-12 / 11) true)
                      (Tree.witness (-35 / 96) true)))))
              (Tree.witness (-37 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 29) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-37 / 96) true)))
          (Tree.split
            (Tree.witness (-192 / 181) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 89) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-64 / 59) true))
                  (Tree.witness (-64 / 59) true)))
              (Tree.witness (-96 / 85) true))))))
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.split
        (Tree.witness (-25 / 64) true)
        (Tree.split
          (Tree.witness (-37 / 96) true)
          (Tree.witness (-192 / 161) true)))))

private theorem cover6RLLRLLRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover6RLLRLLRRTree (by decide +kernel)


private theorem cover6RLLRLLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RLLRLLRL) (hr.symm ▸ cover6RLLRLLRR)


private theorem cover6RLLRLL : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RLLRLLL) (hr.symm ▸ cover6RLLRLLR)

private def cover6RLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 29) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 23) true)
          (Tree.witness (-8 / 7) true))
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.witness (-50000000 / 38852541) true))))
    (Tree.split
      (Tree.witness (-64 / 59) true)
      (Tree.split
        (Tree.witness (-192 / 173) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (1 / 96) false))
            (Tree.witness (1 / 48) false))
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover6RLLRLR : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover6RLLRLRTree (by decide +kernel)


private theorem cover6RLLRL : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6RLLRLL) (hr.symm ▸ cover6RLLRLR)

private def cover6RLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (61 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 3) false)
          (Tree.split
            (Tree.witness (61 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 64) false)
                (Tree.witness (23 / 64) false))
              (Tree.witness (11 / 32) false))))
        (Tree.witness (17 / 64) false)))
    (Tree.split
      (Tree.witness (1 / 4) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.witness (-5 / 12) true))
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.witness (-96 / 71) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (5 / 24) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (23 / 96) false)))
              (Tree.witness (-37 / 96) true))))
        (Tree.witness (41 / 192) false))))

private theorem cover6RLLRRLL : Exterior false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover6RLLRRLLTree (by decide +kernel)

private def cover6RLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (49 / 192) false))))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.split
                  (Tree.witness (49 / 192) false)
                  (Tree.witness (-24 / 23) true)))
              (Tree.witness (5 / 24) false))
            (Tree.split
              (Tree.witness (-192 / 79) false)
              (Tree.witness (-192 / 17) true)))
          (Tree.split
            (Tree.witness (23 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 79) false)
                (Tree.witness (-192 / 173) true))
              (Tree.witness (11 / 48) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 11) false)
              (Tree.split
                (Tree.witness (-96 / 41) false)
                (Tree.split
                  (Tree.witness (15 / 64) false)
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) false)
              (Tree.witness (11 / 48) false))
            (Tree.witness (-50000000 / 18699419) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (15 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 64) false)
            (Tree.witness (-96 / 7) true))
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.witness (-64 / 23) false))))
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.witness (-96 / 5) true))
          (Tree.witness (15 / 64) false)))))

private theorem cover6RLLRRLRLL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover6RLLRRLRLLTree (by decide +kernel)

private def cover6RLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-64 / 5) true))
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.witness (61 / 192) false))
                  (Tree.witness (-50000000 / 18699419) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 157) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-48 / 17) false))))
        (Tree.witness (-50000000 / 18699419) false)))
    (Tree.split
      (Tree.witness (-24) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.witness (13 / 48) false))
        (Tree.witness (-192 / 7) true))))

private theorem cover6RLLRRLRLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6RLLRRLRLRTree (by decide +kernel)


private theorem cover6RLLRRLRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RLLRRLRLL) (hr.symm ▸ cover6RLLRRLRLR)

private def cover6RLLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (1 / 4) false)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (7 / 32) false)))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.witness (17 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 41) false)
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (7 / 32) false))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.witness (-96 / 41) false)
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (-19 / 48) true))))
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 77) false)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (31 / 192) false))))))
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-50000000 / 18699419) false)))))))

private theorem cover6RLLRRLRRLLL : Exterior false false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover6RLLRRLRRLLLTree (by decide +kernel)

private def cover6RLLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.split
          (Tree.witness (-96 / 79) true)
          (Tree.witness (3 / 16) false)))
      (Tree.witness (5 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-192 / 169) true))
            (Tree.witness (-192 / 173) true))
          (Tree.witness (3 / 16) false))
        (Tree.split
          (Tree.witness (-8 / 7) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (-50000000 / 18699419) false)))))
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-6 / 5) true)
                (Tree.witness (-7 / 16) true))
              (Tree.witness (-96 / 79) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (19 / 96) false)))))

private theorem cover6RLLRRLRRLLR : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover6RLLRRLRRLLRTree (by decide +kernel)


private theorem cover6RLLRRLRRLL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover6RLLRRLRRLLL) (hr.symm ▸ cover6RLLRRLRRLLR)

private def cover6RLLRRLRRLRTree : Tree :=
  (Tree.witness (41 / 192) false)

private theorem cover6RLLRRLRRLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover6RLLRRLRRLRTree (by decide +kernel)


private theorem cover6RLLRRLRRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6RLLRRLRRLL) (hr.symm ▸ cover6RLLRRLRRLR)

private def cover6RLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (53 / 192) false))
            (Tree.witness (-15 / 32) true))
          (Tree.witness (-11 / 24) true))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (-83 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (1 / 4) false))
            (Tree.witness (-83 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (37 / 192) false))
            (Tree.witness (-15 / 32) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.witness (-89 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (47 / 192) false)
        (Tree.split
          (Tree.witness (-64 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (13 / 64) false))
              (Tree.witness (1 / 6) false))
            (Tree.witness (-96 / 31) false))))
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.witness (-64 / 21) false)
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.witness (-64 / 19) false))))))

private theorem cover6RLLRRLRRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6RLLRRLRRRTree (by decide +kernel)


private theorem cover6RLLRRLRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RLLRRLRRL) (hr.symm ▸ cover6RLLRRLRRR)


private theorem cover6RLLRRLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RLLRRLRL) (hr.symm ▸ cover6RLLRRLRR)


private theorem cover6RLLRRL : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RLLRRLL) (hr.symm ▸ cover6RLLRRLR)

private def cover6RLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (61 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.split
                  (Tree.witness (-192 / 175) true)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (41 / 192) false)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.witness (7 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 48) false)
                (Tree.witness (17 / 48) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (32 / 7) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (96 / 23) false)))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (4) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 64) false)
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.witness (1 / 6) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.witness (43 / 192) false))))

private theorem cover6RLLRRRL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover6RLLRRRLTree (by decide +kernel)

private def cover6RLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 185) true)
            (Tree.witness (11 / 48) false))
          (Tree.split
            (Tree.witness (-96 / 89) true)
            (Tree.witness (-12) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 91) true)
            (Tree.witness (3 / 16) false))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.witness (-50000000 / 38852541) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 192) false)
                (Tree.witness (-1) true))
              (Tree.witness (-192 / 187) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (-64 / 5) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.witness (-192 / 181) true)))
          (Tree.witness (-48 / 43) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.witness (25000000 / 5300587) false))
          (Tree.witness (-192 / 169) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (41 / 192) false))
          (Tree.witness (-50000000 / 38852541) true)))
      (Tree.witness (-192 / 179) true)))

private theorem cover6RLLRRRRLLL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover6RLLRRRRLLLTree (by decide +kernel)

private def cover6RLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.split
            (Tree.witness (-16) true)
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (192 / 49) false))))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (-48 / 43) true)))
            (Tree.witness (17 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) false)
        (Tree.witness (13 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.witness (-1) true)))
            (Tree.witness (37 / 192) false))
          (Tree.witness (96 / 23) false))
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.split
            (Tree.witness (-96 / 83) true)
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (64 / 17) false)))))))

private theorem cover6RLLRRRRLLR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover6RLLRRRRLLRTree (by decide +kernel)


private theorem cover6RLLRRRRLL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6RLLRRRRLLL) (hr.symm ▸ cover6RLLRRRRLLR)

private def cover6RLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-96 / 7) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) false)
                  (Tree.witness (-64 / 23) false))
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (4) false))
              (Tree.witness (17 / 96) false))
            (Tree.witness (64 / 19) false)))
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (-192 / 5) true))
            (Tree.witness (-192 / 5) true))))
      (Tree.split
        (Tree.witness (4) false)
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (48 / 13) false))
            (Tree.witness (-192 / 5) true))))))

private theorem cover6RLLRRRRLR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6RLLRRRRLRTree (by decide +kernel)


private theorem cover6RLLRRRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RLLRRRRLL) (hr.symm ▸ cover6RLLRRRRLR)

private def cover6RLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.witness (37 / 192) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-64 / 57) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (31 / 192) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.witness (-96 / 85) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) true)))))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 65) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (17 / 96) false))
              (Tree.witness (-96 / 29) false))
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.split
                (Tree.witness (-96 / 73) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-96 / 73) true))
            (Tree.witness (-96 / 71) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-192 / 149) true))
            (Tree.witness (-4 / 3) true))))))

private theorem cover6RLLRRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover6RLLRRRRRTree (by decide +kernel)


private theorem cover6RLLRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RLLRRRRL) (hr.symm ▸ cover6RLLRRRRR)


private theorem cover6RLLRRR : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RLLRRRL) (hr.symm ▸ cover6RLLRRRR)


private theorem cover6RLLRR : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6RLLRRL) (hr.symm ▸ cover6RLLRRR)


private theorem cover6RLLR : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6RLLRL) (hr.symm ▸ cover6RLLRR)

public theorem cover6RLLR_checked : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover6RLLR

end CFM.Six.PhaseCover
