module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.witness (-71 / 192) true))
      (Tree.witness (32 / 21) false))
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (12 / 7) false))))
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (192 / 113) false))
              (Tree.witness (-19 / 48) true))))
        (Tree.witness (-7 / 16) true))))

private theorem cover4LRRLLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover4LRRLLLLTree (by decide +kernel)

private def cover4LRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 39) false)
            (Tree.witness (-21 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (192 / 125) false))
              (Tree.witness (96 / 59) false))
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.split
                      (Tree.witness (192 / 121) false)
                      (Tree.witness (-5 / 16) true)))
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-1 / 3) true)))))
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-61 / 192) true)))
            (Tree.witness (-67 / 192) true))))
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.witness (-73 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (8 / 5) false)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-71 / 192) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (48 / 11) true)))
      (Tree.witness (96 / 67) false)))

private theorem cover4LRRLLLRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover4LRRLLLRLTree (by decide +kernel)

private def cover4LRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.witness (1 / 4) true)
              (Tree.witness (-19 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.witness (21 / 32) false)
              (Tree.witness (-35 / 96) true)))
          (Tree.witness (49 / 192) true)))
      (Tree.witness (-35 / 96) true))
    (Tree.witness (-73 / 192) true))

private theorem cover4LRRLLLRRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4LRRLLLRRLTree (by decide +kernel)

private def cover4LRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-3 / 8) true)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (12 / 7) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 4) true)
              (Tree.witness (-37 / 96) true))
            (Tree.witness (64 / 39) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 4) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (23 / 96) true))
                  (Tree.witness (39 / 64) false)))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.witness (43 / 192) true)))))
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.witness (43 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) true)
                (Tree.witness (192 / 41) true))
              (Tree.witness (192 / 127) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.witness (-41 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.witness (-73 / 192) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (121 / 192) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-77 / 192) true)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (96 / 25) true))
                (Tree.witness (64 / 15) true)))))))
    (Tree.split
      (Tree.witness (64 / 51) false)
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.witness (192 / 133) false))
          (Tree.witness (-79 / 192) true)))))

private theorem cover4LRRLLLRRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover4LRRLLLRRRTree (by decide +kernel)


private theorem cover4LRRLLLRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRRLLLRRL) (hr.symm ▸ cover4LRRLLLRRR)


private theorem cover4LRRLLLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4LRRLLLRL) (hr.symm ▸ cover4LRRLLLRR)


private theorem cover4LRRLLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4LRRLLLL) (hr.symm ▸ cover4LRRLLLR)

private def cover4LRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-71 / 192) true)))
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-27 / 64) true))))
          (Tree.witness (-19 / 48) true)))
      (Tree.witness (-5 / 12) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (-3 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (64 / 15) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-27 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (-73 / 192) true))
                    (Tree.witness (-25 / 64) true))
                  (Tree.witness (96 / 65) false))
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (24 / 17) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (24 / 17) false))
                (Tree.witness (-29 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (24 / 17) false)
                      (Tree.witness (-5 / 12) true))))
                (Tree.witness (-83 / 192) true))))))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.witness (96 / 23) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (192 / 43) true))))
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (-79 / 192) true))))
          (Tree.witness (-7 / 16) true)))))

private theorem cover4LRRLLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover4LRRLLRTree (by decide +kernel)


private theorem cover4LRRLL : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4LRRLLL) (hr.symm ▸ cover4LRRLLR)

private def cover4LRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.witness (95 / 96) false))
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (192 / 163) false))))
        (Tree.split
          (Tree.witness (4 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192) true)
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.witness (64) true)))
                (Tree.witness (-47 / 96) true))
              (Tree.witness (48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (-17 / 32) true))
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (64 / 51) false))))))
      (Tree.split
        (Tree.witness (8 / 7) false)
        (Tree.witness (-95 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 27) false)
        (Tree.witness (192 / 163) false))
      (Tree.witness (96 / 83) false)))

private theorem cover4LRRLRL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover4LRRLRLTree (by decide +kernel)

private def cover4LRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 157) false)
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-91 / 192) true)))
          (Tree.witness (-89 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 59) false)
                (Tree.witness (64 / 3) true))
              (Tree.witness (95 / 96) false)))
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.witness (-95 / 192) true)))))
      (Tree.split
        (Tree.witness (-91 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-33 / 64) true))
              (Tree.witness (-103 / 192) true)))
          (Tree.witness (-17 / 32) true))))
    (Tree.witness (-95 / 192) true))

private theorem cover4LRRLRRL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover4LRRLRRLTree (by decide +kernel)

private def cover4LRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.split
              (Tree.witness (-48 / 35) true)
              (Tree.witness (192 / 155) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-3) false)
              (Tree.witness (-15 / 32) true))
            (Tree.split
              (Tree.witness (-192 / 143) true)
              (Tree.witness (-43 / 96) true))))
        (Tree.split
          (Tree.witness (12 / 11) false)
          (Tree.witness (-16 / 5) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.witness (-16 / 11) true))
                (Tree.witness (96 / 77) false))
              (Tree.witness (-89 / 192) true)))
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (-64 / 45) true))
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-47 / 96) true)))
              (Tree.witness (-47 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 7) false)
                (Tree.split
                  (Tree.witness (192 / 163) false)
                  (Tree.witness (192 / 19) true)))
              (Tree.witness (48 / 41) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 41) true)
                (Tree.split
                  (Tree.witness (64 / 57) false)
                  (Tree.witness (-64 / 17) false)))
              (Tree.witness (47 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 55) false)
              (Tree.witness (-13 / 24) true))
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.split
                (Tree.witness (-64 / 19) false)
                (Tree.witness (-35 / 64) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.witness (89 / 96) false))
      (Tree.witness (-95 / 192) true)))

private theorem cover4LRRLRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover4LRRLRRRTree (by decide +kernel)


private theorem cover4LRRLRR : Exterior false true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRRLRRL) (hr.symm ▸ cover4LRRLRRR)


private theorem cover4LRRLR : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4LRRLRL) (hr.symm ▸ cover4LRRLRR)


private theorem cover4LRRL : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRRLL) (hr.symm ▸ cover4LRRLR)

private def cover4LRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 121) false)
      (Tree.split
        (Tree.witness (8 / 5) false)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (64 / 43) false))
          (Tree.witness (48 / 31) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 31) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 5) false)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (192 / 47) true)))
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.witness (-31 / 64) true)))
          (Tree.witness (192 / 127) false)))
      (Tree.split
        (Tree.witness (96 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 11) false)
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-95 / 192) true))
                    (Tree.witness (4) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (-29 / 64) true))
                (Tree.witness (192 / 59) true))))
          (Tree.witness (48 / 13) true)))))

private theorem cover4LRRRL : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 cover4LRRRLTree (by decide +kernel)

private def cover4LRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 157) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (96 / 71) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-107 / 192) true)
                    (Tree.witness (192 / 131) false))
                  (Tree.witness (-113 / 192) true)))
              (Tree.witness (-115 / 192) true)))
          (Tree.witness (96 / 71) false))
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.witness (192 / 157) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.witness (48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 23) false)
                      (Tree.split
                        (Tree.witness (4 / 3) false)
                        (Tree.witness (-1 / 2) true)))
                    (Tree.witness (24 / 17) false))
                  (Tree.witness (192 / 151) false))))
            (Tree.split
              (Tree.witness (8 / 7) false)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-35 / 64) true)
                          (Tree.split
                            (Tree.witness (-48 / 13) false)
                            (Tree.witness (-53 / 96) true)))
                        (Tree.witness (-53 / 96) true))
                      (Tree.witness (-96 / 25) false))
                    (Tree.split
                      (Tree.witness (48 / 37) false)
                      (Tree.split
                        (Tree.witness (32 / 25) false)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-55 / 96) true)))))
          (Tree.witness (192 / 145) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-17 / 32) true))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (24 / 19) false)))))

private theorem cover4LRRRR : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover4LRRRRTree (by decide +kernel)


private theorem cover4LRRR : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRRRL) (hr.symm ▸ cover4LRRRR)


private theorem cover4LRR : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRRL) (hr.symm ▸ cover4LRRR)

public theorem cover4LRR_checked : Exterior false true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover4LRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLLTree : Tree :=
  (Tree.witness (-8 / 3) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 25) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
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
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-29 / 48) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-32 / 25) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-8 / 3) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-32 / 25) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-32 / 25) false)))
                  (Tree.witness (25000000 / 5300587) true)))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (61 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (61 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.witness (-8 / 3) true))))))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (61 / 256), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (61 / 256), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (61 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (61 / 256), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLLTree : Tree :=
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
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLRTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (5 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 149) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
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
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (192 / 41) true))))
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-119 / 192) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-1638027 / 6250000) true)
                                (Tree.split
                                  (Tree.witness (-17 / 64) true)
                                  (Tree.witness (-59 / 96) true)))
                              (Tree.split
                                (Tree.witness (-17 / 64) true)
                                (Tree.witness (-59 / 96) true))))
                          (Tree.witness (29 / 192) false))))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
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
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-17 / 64) true)
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (-119 / 192) true)
                                      (Tree.witness (-1638027 / 6250000) true))
                                    (Tree.witness (29 / 192) false)))
                                (Tree.split
                                  (Tree.witness (29 / 192) false)
                                  (Tree.witness (-59 / 96) true)))
                              (Tree.witness (29 / 192) false)))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (29 / 192) false)
                                (Tree.witness (-119 / 192) true))
                              (Tree.witness (15679283 / 100000000) false)))))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (32 / 7) true)
                                  (Tree.witness (-119 / 192) true))
                                (Tree.witness (-119 / 192) true))
                              (Tree.witness (-119 / 192) true)))
                          (Tree.witness (29 / 192) false))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (192 / 41) true)))))
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-96 / 73) false))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-64 / 49) false))
                      (Tree.witness (32 / 7) true)))
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (-96 / 73) false)
                      (Tree.witness (32 / 7) true))))
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-96 / 73) false))
              (Tree.witness (-48 / 37) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-61 / 96) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (7 / 48) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-121 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (7 / 48) false))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (32 / 7) true))))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-121 / 192) true))
        (Tree.witness (-5 / 8) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (-96 / 73) false)))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (32 / 7) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (7 / 48) false)))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-61 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-96 / 73) false)))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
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
                      (Tree.witness (7 / 48) false)))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (7 / 48) false)))
                  (Tree.witness (32 / 7) true))
                (Tree.witness (7 / 48) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (32 / 7) true))))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (32 / 7) true))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (32 / 7) true))))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-121 / 192) true)))))
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (9 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (32 / 7) true))))
                  (Tree.witness (7 / 48) false)))
              (Tree.witness (192 / 43) true))
            (Tree.witness (7 / 48) false)))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true)))))
          (Tree.witness (-5 / 8) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-121 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 8) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-64 / 49) false))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-121 / 192) true)))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-61 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRLTree : Tree :=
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (32 / 7) true)))))
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-121 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-13 / 48) true))))
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (32 / 7) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (192 / 43) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (141 / 256), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (141 / 256), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-61 / 96) true)
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-121 / 192) true))))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-121 / 192) true))))
    (Tree.split
      (Tree.witness (-121 / 192) true)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-121 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (141 / 256), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (141 / 256), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (141 / 256), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (141 / 256), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.witness (32 / 7) true)))
    (Tree.witness (-5 / 8) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-87 / 256), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-87 / 256), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-87 / 256), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLRTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.witness (32 / 7) true)))
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (-121 / 192) true))
                        (Tree.witness (-121 / 192) true))
                      (Tree.witness (-121 / 192) true))))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 43) true)
                            (Tree.split
                              (Tree.witness (-121 / 192) true)
                              (Tree.witness (-13 / 48) true)))
                          (Tree.witness (-5 / 8) true))
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-5 / 8) true)))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-5 / 8) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (7 / 48) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-61 / 96) true)
                              (Tree.split
                                (Tree.witness (-13 / 48) true)
                                (Tree.witness (-121 / 192) true)))
                            (Tree.witness (7 / 48) false)))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (32 / 7) true)
                            (Tree.witness (7 / 48) false))
                          (Tree.witness (-121 / 192) true)))
                      (Tree.witness (7 / 48) false))))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-41 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.witness (-31 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 41) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-64 / 49) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-96 / 73) false))
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (32 / 7) true))))
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (-96 / 73) false))))))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (32 / 7) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-64 / 49) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (7 / 48) false)))
            (Tree.witness (7 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-96 / 73) false))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (43 / 64), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (43 / 64), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (43 / 64), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLRTree : Tree :=
  (Tree.witness (-96 / 73) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (7 / 48) false))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (32 / 7) true))))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLLTree : Tree :=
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
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (7 / 48) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (-96 / 73) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-96 / 73) false)
                              (Tree.witness (32 / 7) true))
                            (Tree.split
                              (Tree.witness (29 / 192) false)
                              (Tree.split
                                (Tree.witness (7 / 48) false)
                                (Tree.witness (-96 / 73) false))))
                          (Tree.witness (-17 / 64) true))
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (32 / 7) true))
                            (Tree.witness (7 / 48) false)))
                        (Tree.witness (7 / 48) false)))
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.witness (7 / 48) false))))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (192 / 43) true))
                        (Tree.witness (7 / 48) false))))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (7 / 48) false))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (7 / 48) false))))))
        (Tree.witness (7 / 48) false)))
    (Tree.witness (9 / 64) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLLTree : Tree :=
  (Tree.witness (-41 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLLTree : Tree :=
  (Tree.witness (-96 / 73) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-64 / 49) false)))))
        (Tree.witness (-96 / 73) false))
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (32 / 7) true))
        (Tree.witness (-96 / 73) false))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (7 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-96 / 73) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-96 / 73) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (7 / 48) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-17 / 64) true))
                  (Tree.witness (7 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (7 / 48) false)))
                  (Tree.witness (7 / 48) false))))))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-96 / 73) false)))
            (Tree.witness (7 / 48) false))))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (192 / 43) true))))
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-96 / 73) false))
              (Tree.witness (192 / 43) true))
            (Tree.witness (7 / 48) false))))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 48) false)
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-96 / 73) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLRTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))))
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-96 / 73) false))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-41 / 64) true))))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (9 / 64) false)))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (9 / 64) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-121 / 192) true))
    (Tree.witness (-121 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (9 / 64) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-64 / 49) false)))
      (Tree.witness (9 / 64) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.witness (32 / 7) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-125 / 192) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 73) false)
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true)))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-31 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLRR

end CFM.Six.PhaseCover
