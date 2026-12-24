module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (24) true)
          (Tree.split
            (Tree.witness (64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-32) true)
                          (Tree.witness (96 / 65) false))
                        (Tree.witness (192 / 5) true)))
                    (Tree.split
                      (Tree.witness (96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-64) true)
                          (Tree.witness (27 / 64) false))
                        (Tree.split
                          (Tree.witness (-192) true)
                          (Tree.witness (83 / 192) false)))))
                  (Tree.witness (-192 / 5) true)))
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 3) true)
                    (Tree.split
                      (Tree.witness (192 / 7) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192) true)
                          (Tree.witness (192 / 121) false))
                        (Tree.witness (192 / 13) true))))
                  (Tree.witness (-96) true))))))
        (Tree.witness (-192 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (64 / 47) false)))
          (Tree.split
            (Tree.witness (48) true)
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (-96) true))))))
        (Tree.witness (-192 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.witness (96 / 53) false))
              (Tree.witness (192 / 127) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (64 / 41) false))
              (Tree.witness (192 / 131) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192) true)
                (Tree.split
                  (Tree.witness (192 / 109) false)
                  (Tree.witness (-192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (-192) true))
                (Tree.witness (8 / 5) false)))
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (192 / 5) true))
                (Tree.witness (3 / 2) false)))))
        (Tree.witness (192 / 5) true))))

private theorem cover4LRLLRLL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover4LRLLRLLTree (by decide +kernel)

private def cover4LRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192) true)
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.witness (-192 / 7) true))

private theorem cover4LRLLRLRLL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4LRLLRLRLLTree (by decide +kernel)

private def cover4LRLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) true)
                (Tree.split
                  (Tree.witness (-96) true)
                  (Tree.witness (3 / 32) true)))
              (Tree.witness (3 / 32) true)))
          (Tree.witness (-64) true)))
      (Tree.split
        (Tree.witness (96) true)
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.witness (192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (19 / 192) true))
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (7 / 64) true)))
          (Tree.witness (-32) true))
        (Tree.witness (5 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) true)
                    (Tree.witness (-64 / 47) true))))
              (Tree.witness (-96 / 71) true))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (5 / 48) true))
                (Tree.witness (-96 / 73) true))))
          (Tree.witness (-64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) true)
                (Tree.witness (96 / 65) false))
              (Tree.witness (19 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.witness (13 / 192) true))
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.split
                (Tree.witness (11 / 192) true)
                (Tree.witness (16) true))))))))

private theorem cover4LRLLRLRLRLL : Exterior false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover4LRLLRLRLRLLTree (by decide +kernel)

private def cover4LRLLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192) true)
                (Tree.witness (3 / 32) true))
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (192 / 127) false)))
            (Tree.split
              (Tree.witness (3 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) true)
                  (Tree.witness (5 / 48) true))
                (Tree.witness (1 / 12) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (83 / 192) false)
                  (Tree.witness (-48) true))
                (Tree.witness (5 / 12) false))
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.witness (41 / 96) false)))
            (Tree.split
              (Tree.witness (43 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (83 / 192) false)
                  (Tree.witness (192) true))
                (Tree.witness (5 / 48) true)))))
        (Tree.witness (96) true)))
    (Tree.split
      (Tree.witness (192 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (192 / 119) false))
              (Tree.witness (64 / 41) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.witness (192) true))
                (Tree.witness (7 / 64) true))
              (Tree.witness (192 / 133) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (192 / 121) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 96) false)
                  (Tree.witness (64) true))
                (Tree.witness (41 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-3) false))
                (Tree.witness (3 / 2) false)))))
        (Tree.witness (192 / 5) true))))

private theorem cover4LRLLRLRLRLRL : Exterior false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4LRLLRLRLRLRLTree (by decide +kernel)

private def cover4LRLLRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 71) false)
              (Tree.witness (19 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (23 / 192) true)
                (Tree.witness (-48) true))))
          (Tree.split
            (Tree.witness (7 / 64) true)
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (19 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (23 / 48) false))
            (Tree.witness (-48 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (19 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (89 / 192) false)))))
      (Tree.witness (-64) true))
    (Tree.split
      (Tree.witness (7 / 64) true)
      (Tree.split
        (Tree.witness (13 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 96) true)
            (Tree.witness (24) true))
          (Tree.witness (13 / 192) true)))))

private theorem cover4LRLLRLRLRLRRL : Exterior false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 cover4LRLLRLRLRLRRLTree (by decide +kernel)

private def cover4LRLLRLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24) true)
          (Tree.witness (192 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) true)
                (Tree.witness (89 / 192) false))
              (Tree.witness (96) true)))
          (Tree.witness (-192 / 145) true)))
      (Tree.split
        (Tree.witness (-48 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.witness (43 / 96) false)
              (Tree.witness (-192 / 71) false)))
          (Tree.witness (-4 / 3) true))))
    (Tree.witness (-192 / 67) false))

private theorem cover4LRLLRLRLRLRRRL : Exterior false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) 4 cover4LRLLRLRLRLRRRLTree (by decide +kernel)

private def cover4LRLLRLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) true)
              (Tree.witness (19 / 192) true))
            (Tree.witness (1 / 12) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 125) false)
              (Tree.witness (192 / 7) true))
            (Tree.witness (192 / 125) false)))
        (Tree.split
          (Tree.witness (17 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) true)
                (Tree.witness (43 / 96) false))
              (Tree.split
                (Tree.witness (3 / 32) true)
                (Tree.split
                  (Tree.witness (16) true)
                  (Tree.witness (3 / 32) true))))
            (Tree.witness (17 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (83 / 192) false)
              (Tree.witness (64 / 3) true))
            (Tree.witness (5 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 24) false)
              (Tree.witness (192 / 11) true))
            (Tree.witness (43 / 96) false)))
        (Tree.split
          (Tree.witness (7 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 16) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 64) false)
                    (Tree.split
                      (Tree.witness (-192 / 67) false)
                      (Tree.witness (85 / 192) false)))
                  (Tree.split
                    (Tree.witness (17 / 192) true)
                    (Tree.split
                      (Tree.witness (-4 / 3) true)
                      (Tree.witness (17 / 192) true))))
                (Tree.witness (29 / 64) false)))
            (Tree.witness (5 / 12) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 7) true)
        (Tree.split
          (Tree.witness (13 / 192) true)
          (Tree.split
            (Tree.witness (48) true)
            (Tree.witness (11 / 192) true))))
      (Tree.split
        (Tree.witness (64 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 65) false)
            (Tree.witness (11 / 192) true))
          (Tree.split
            (Tree.witness (-192 / 65) false)
            (Tree.split
              (Tree.witness (1 / 12) true)
              (Tree.witness (32) true)))))))

private theorem cover4LRLLRLRLRLRRRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) 4 cover4LRLLRLRLRLRRRRTree (by decide +kernel)


private theorem cover4LRLLRLRLRLRRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover4LRLLRLRLRLRRRL) (hr.symm ▸ cover4LRLLRLRLRLRRRR)


private theorem cover4LRLLRLRLRLRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover4LRLLRLRLRLRRL) (hr.symm ▸ cover4LRLLRLRLRLRRR)


private theorem cover4LRLLRLRLRLR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LRLLRLRLRLRL) (hr.symm ▸ cover4LRLLRLRLRLRR)


private theorem cover4LRLLRLRLRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LRLLRLRLRLL) (hr.symm ▸ cover4LRLLRLRLRLR)

private def cover4LRLLRLRLRRTree : Tree :=
  (Tree.witness (64) true)

private theorem cover4LRLLRLRLRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover4LRLLRLRLRRTree (by decide +kernel)


private theorem cover4LRLLRLRLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLLRLRLRL) (hr.symm ▸ cover4LRLLRLRLRR)


private theorem cover4LRLLRLRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRLLRLRLL) (hr.symm ▸ cover4LRLLRLRLR)

private def cover4LRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96) true)
          (Tree.witness (-192 / 139) true))
        (Tree.witness (-64 / 49) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 71) false)
          (Tree.witness (-192 / 137) true))
        (Tree.witness (-96 / 73) true)))
    (Tree.witness (-64 / 19) false))

private theorem cover4LRLLRLRRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4LRLLRLRRLTree (by decide +kernel)

private def cover4LRLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 23) false)
          (Tree.witness (-192) true))
        (Tree.witness (192 / 143) false))
      (Tree.witness (192 / 139) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) true)
          (Tree.witness (48) true))
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 133) true)
                  (Tree.witness (1 / 16) true))
                (Tree.witness (64 / 45) false)))
            (Tree.split
              (Tree.witness (96 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (7 / 96) true))
                (Tree.witness (96 / 71) false))))))
      (Tree.witness (64 / 49) false)))

private theorem cover4LRLLRLRRRLL : Exterior false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover4LRLLRLRRRLLTree (by decide +kernel)

private def cover4LRLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.split
              (Tree.witness (192 / 11) true)
              (Tree.split
                (Tree.witness (-192 / 67) false)
                (Tree.split
                  (Tree.witness (-192 / 149) true)
                  (Tree.witness (32 / 3) true)))))
          (Tree.witness (-3) false))
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.witness (16) true)))
      (Tree.witness (96 / 77) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 143) true)
            (Tree.witness (-64 / 47) true))
          (Tree.witness (-64 / 21) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 127) false)
                    (Tree.witness (64 / 5) true))
                  (Tree.witness (32 / 21) false))
                (Tree.witness (96 / 65) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (11 / 24) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-192 / 143) true)
                            (Tree.witness (192 / 131) false))
                          (Tree.witness (192 / 133) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-96 / 73) true)
                            (Tree.witness (64 / 45) false))
                          (Tree.witness (-96 / 71) true)))
                      (Tree.witness (-3) false)))
                  (Tree.witness (192 / 133) false))
                (Tree.witness (32 / 23) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 7) true)
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.split
                  (Tree.witness (-192 / 133) true)
                  (Tree.witness (192 / 137) false))))
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 7) true)
                        (Tree.split
                          (Tree.witness (7 / 96) true)
                          (Tree.witness (64 / 45) false)))
                      (Tree.split
                        (Tree.witness (12) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-3) false)
                            (Tree.witness (1 / 16) true))
                          (Tree.witness (192 / 145) false))))
                    (Tree.witness (-192 / 59) false)))
                (Tree.split
                  (Tree.witness (-96 / 31) false)
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (-64 / 19) false))))))))
      (Tree.split
        (Tree.witness (-32 / 23) true)
        (Tree.witness (192 / 151) false))))

private theorem cover4LRLLRLRRRLR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover4LRLLRLRRRLRTree (by decide +kernel)


private theorem cover4LRLLRLRRRL : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LRLLRLRRRLL) (hr.symm ▸ cover4LRLLRLRRRLR)

private def cover4LRLLRLRRRRTree : Tree :=
  (Tree.witness (192 / 17) true)

private theorem cover4LRLLRLRRRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover4LRLLRLRRRRTree (by decide +kernel)


private theorem cover4LRLLRLRRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLLRLRRRL) (hr.symm ▸ cover4LRLLRLRRRR)


private theorem cover4LRLLRLRR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRLLRLRRL) (hr.symm ▸ cover4LRLLRLRRR)


private theorem cover4LRLLRLR : Exterior false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLLRLRL) (hr.symm ▸ cover4LRLLRLRR)


private theorem cover4LRLLRL : Exterior false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRLLRLL) (hr.symm ▸ cover4LRLLRLR)

private def cover4LRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.witness (-192 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.witness (-23 / 48) true))
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 192) true)
                    (Tree.witness (64 / 3) true))
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (-33 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (83 / 192) false)
                      (Tree.split
                        (Tree.witness (-96) true)
                        (Tree.witness (19 / 48) false)))
                    (Tree.split
                      (Tree.witness (83 / 192) false)
                      (Tree.split
                        (Tree.witness (48) true)
                        (Tree.witness (77 / 192) false))))
                  (Tree.witness (79 / 192) false))
                (Tree.witness (96) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192) true)
                        (Tree.witness (13 / 32) false))
                      (Tree.witness (96 / 7) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32) true)
                        (Tree.witness (13 / 32) false))
                      (Tree.split
                        (Tree.witness (24) true)
                        (Tree.witness (192 / 125) false))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (27 / 64) false)
                      (Tree.split
                        (Tree.witness (-15 / 32) true)
                        (Tree.witness (25 / 64) false)))
                    (Tree.split
                      (Tree.witness (27 / 64) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (25 / 64) false)))))
                (Tree.witness (192 / 5) true)))))
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (25 / 64) false)
                (Tree.witness (-103 / 192) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (27 / 64) false)
                (Tree.witness (-33 / 64) true))))))
      (Tree.witness (32) true)))

private theorem cover4LRLLRRLL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover4LRLLRRLLTree (by decide +kernel)

private def cover4LRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (-192 / 5) true))
              (Tree.witness (-29 / 64) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 16) true)
                    (Tree.witness (-48 / 17) false))
                  (Tree.witness (-83 / 192) true))
                (Tree.witness (-48 / 17) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-89 / 192) true))
          (Tree.witness (-50000000 / 18699419) false)))
      (Tree.split
        (Tree.witness (-192) true)
        (Tree.witness (-64 / 21) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (-64) true))
              (Tree.witness (-23 / 48) true))
            (Tree.witness (-91 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.witness (-192 / 71) false))
                (Tree.witness (-48 / 17) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.split
                    (Tree.witness (-91 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 35) false)
                        (Tree.witness (192 / 131) false))
                      (Tree.split
                        (Tree.witness (-85 / 192) true)
                        (Tree.witness (96 / 61) false)))))
                (Tree.witness (16) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (96 / 7) true))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.witness (-97 / 192) true))))))
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 2) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (25 / 64) false))
                      (Tree.witness (-23 / 48) true)))
                  (Tree.witness (-95 / 192) true))
                (Tree.witness (-33 / 64) true)))
            (Tree.witness (-91 / 192) true))))
      (Tree.split
        (Tree.witness (96 / 5) true)
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.witness (-96 / 29) false)))))

private theorem cover4LRLLRRLR : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover4LRLLRRLRTree (by decide +kernel)


private theorem cover4LRLLRRL : Exterior false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLLRRLL) (hr.symm ▸ cover4LRLLRRLR)

private def cover4LRLLRRRLLTree : Tree :=
  (Tree.witness (-192 / 71) false)

private theorem cover4LRLLRRRLL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4LRLLRRRLLTree (by decide +kernel)

private def cover4LRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.witness (7 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 23) false)
                    (Tree.split
                      (Tree.witness (13 / 32) false)
                      (Tree.witness (192) true)))
                  (Tree.witness (32) true)))
              (Tree.witness (-48 / 17) false))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 35) false)
                    (Tree.witness (13 / 32) false))
                  (Tree.split
                    (Tree.witness (-192 / 67) false)
                    (Tree.split
                      (Tree.witness (13 / 32) false)
                      (Tree.witness (96 / 7) true))))
                (Tree.split
                  (Tree.witness (43 / 96) false)
                  (Tree.split
                    (Tree.witness (-192 / 67) false)
                    (Tree.witness (5 / 12) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 12) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (25 / 64) false)))
                (Tree.witness (7 / 16) false)))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.witness (-64 / 23) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.witness (5 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 17) false)
                    (Tree.witness (13 / 192) true))
                  (Tree.split
                    (Tree.witness (-64 / 23) false)
                    (Tree.witness (7 / 16) false)))
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.split
                    (Tree.witness (-48 / 17) false)
                    (Tree.witness (1 / 16) true))))
              (Tree.witness (-32 / 11) false))))
        (Tree.split
          (Tree.witness (-192 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.split
                    (Tree.witness (-3) false)
                    (Tree.witness (13 / 32) false)))
                (Tree.witness (41 / 96) false))
              (Tree.witness (5 / 12) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 21) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 23) false)
                    (Tree.witness (41 / 96) false))
                  (Tree.witness (-64 / 21) false)))
              (Tree.witness (-192 / 67) false))))))
    (Tree.split
      (Tree.witness (-192 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (79 / 192) false))
        (Tree.witness (-48 / 17) false))))

private theorem cover4LRLLRRRLRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover4LRLLRRRLRLTree (by decide +kernel)

private def cover4LRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 3) true)
    (Tree.witness (-3) false))

private theorem cover4LRLLRRRLRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover4LRLLRRRLRRTree (by decide +kernel)


private theorem cover4LRLLRRRLR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLLRRRLRL) (hr.symm ▸ cover4LRLLRRRLRR)


private theorem cover4LRLLRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRLLRRRLL) (hr.symm ▸ cover4LRLLRRRLR)

private def cover4LRLLRRRRLTree : Tree :=
  (Tree.witness (-192 / 65) false)

private theorem cover4LRLLRRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4LRLLRRRRLTree (by decide +kernel)

private def cover4LRLLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (48 / 31) false))
              (Tree.witness (8) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.witness (-48 / 17) false))
                  (Tree.witness (-64 / 23) false))
                (Tree.witness (192 / 131) false))
              (Tree.witness (192 / 137) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (13 / 32) false)
                  (Tree.witness (-192 / 67) false)))
              (Tree.split
                (Tree.witness (-192 / 67) false)
                (Tree.witness (3 / 2) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.witness (79 / 192) false))
              (Tree.split
                (Tree.witness (-192 / 67) false)
                (Tree.witness (24 / 17) false)))))
        (Tree.split
          (Tree.witness (64 / 5) true)
          (Tree.witness (-32 / 11) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.witness (192 / 139) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 23) false)
              (Tree.witness (-11 / 24) true))
            (Tree.witness (-64 / 21) false)))
        (Tree.witness (-3) false))
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-32 / 11) false))
                (Tree.witness (3 / 2) false))
              (Tree.witness (192 / 133) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 23) true)
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.witness (64 / 47) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.witness (-1 / 2) true))
            (Tree.witness (-64 / 19) false))))))

private theorem cover4LRLLRRRRRLLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4LRLLRRRRRLLLTree (by decide +kernel)

private def cover4LRLLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 11) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 43) false)
                      (Tree.witness (43 / 96) false))
                    (Tree.witness (85 / 192) false))
                  (Tree.witness (-48 / 17) false))
                (Tree.split
                  (Tree.witness (79 / 192) false)
                  (Tree.split
                    (Tree.witness (16 / 11) false)
                    (Tree.witness (79 / 192) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (-192 / 65) false))
                (Tree.witness (64 / 43) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 16) false)
                  (Tree.witness (-32 / 11) false))
                (Tree.witness (79 / 192) false))
              (Tree.split
                (Tree.witness (-64 / 47) true)
                (Tree.witness (24 / 17) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 23) false)
                (Tree.witness (77 / 192) false))
              (Tree.split
                (Tree.witness (-32 / 11) false)
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.witness (-64 / 21) false))))
            (Tree.split
              (Tree.witness (83 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 143) true)
                (Tree.witness (41 / 96) false)))))
        (Tree.witness (-16 / 5) false)))
    (Tree.split
      (Tree.witness (-32 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 59) false)
                (Tree.witness (192 / 133) false))
              (Tree.witness (192 / 139) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) true)
                (Tree.witness (64 / 47) false))
              (Tree.witness (64 / 49) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3) false)
                (Tree.witness (48 / 7) true))
              (Tree.witness (96 / 73) false))
            (Tree.split
              (Tree.witness (-192 / 55) false)
              (Tree.witness (192 / 151) false)))
          (Tree.witness (-96 / 29) false)))))

private theorem cover4LRLLRRRRRLLR : Exterior false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4LRLLRRRRRLLRTree (by decide +kernel)


private theorem cover4LRLLRRRRRLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LRLLRRRRRLLL) (hr.symm ▸ cover4LRLLRRRRRLLR)

private def cover4LRLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 23) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (5 / 12) false)
                    (Tree.witness (-48 / 17) false))))
              (Tree.witness (-3) false))
            (Tree.witness (-48 / 17) false))
          (Tree.witness (-48 / 17) false)))
      (Tree.split
        (Tree.witness (-48 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 67) false)
                  (Tree.split
                    (Tree.witness (3 / 2) false)
                    (Tree.witness (-192 / 65) false)))
                (Tree.witness (-89 / 192) true)))
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.split
                (Tree.witness (-3) false)
                (Tree.witness (-31 / 64) true))))
          (Tree.witness (-96 / 31) false))))
    (Tree.split
      (Tree.witness (-96 / 31) false)
      (Tree.split
        (Tree.witness (-64 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) true)
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (-3) false)))
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (192 / 139) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) true)
                  (Tree.split
                    (Tree.witness (41 / 96) false)
                    (Tree.witness (-64 / 21) false)))
                (Tree.split
                  (Tree.witness (-4 / 3) true)
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.witness (-96 / 29) false)))))
            (Tree.witness (-24 / 7) false))
          (Tree.witness (-96 / 31) false)))))

private theorem cover4LRLLRRRRRLR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover4LRLLRRRRRLRTree (by decide +kernel)


private theorem cover4LRLLRRRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LRLLRRRRRLL) (hr.symm ▸ cover4LRLLRRRRRLR)

private def cover4LRLLRRRRRRTree : Tree :=
  (Tree.witness (-192 / 55) false)

private theorem cover4LRLLRRRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover4LRLLRRRRRRTree (by decide +kernel)


private theorem cover4LRLLRRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LRLLRRRRRL) (hr.symm ▸ cover4LRLLRRRRRR)


private theorem cover4LRLLRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LRLLRRRRL) (hr.symm ▸ cover4LRLLRRRRR)


private theorem cover4LRLLRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LRLLRRRL) (hr.symm ▸ cover4LRLLRRRR)


private theorem cover4LRLLRR : Exterior false true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LRLLRRL) (hr.symm ▸ cover4LRLLRRR)


private theorem cover4LRLLR : Exterior false true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4LRLLRL) (hr.symm ▸ cover4LRLLRR)

public theorem cover4LRLLR_checked : Exterior false true true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover4LRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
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
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-17 / 64) true))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (192 / 41) true))
            (Tree.split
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
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (192 / 41) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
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
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (5 / 32) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLRTree : Tree :=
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (5 / 32) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLLTree : Tree :=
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
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-192 / 149) false)))))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-192 / 149) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false)))))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.witness (-48 / 37) false))
      (Tree.split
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
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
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
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRLTree : Tree :=
  (Tree.split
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
                (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (533 / 1024), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (533 / 1024), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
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
                      (Tree.witness (-39 / 64) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (-48 / 37) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (533 / 1024), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (533 / 1024), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (533 / 1024), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (533 / 1024), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-385 / 1024), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-385 / 1024), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))))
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
              (Tree.witness (5 / 32) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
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
                      (Tree.witness (-48 / 37) false)))))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-192 / 149) false))))))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 149) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRLTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (5 / 32) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRLTree : Tree :=
  (Tree.split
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
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false)))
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
                  (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 149) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRLTree : Tree :=
  (Tree.split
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false))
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
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (5 / 32) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-59 / 96) true))
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-59 / 96) true)))
                  (Tree.witness (15679283 / 100000000) false))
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-59 / 96) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-39 / 64) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (5 / 32) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.witness (-48 / 37) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-39 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRRTree : Tree :=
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
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-48 / 37) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-59 / 96) true))
                        (Tree.witness (-59 / 96) true))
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
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (5 / 32) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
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
                  (Tree.witness (-17 / 64) true)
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
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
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
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLRTree : Tree :=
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
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRRRL

end CFM.Six.PhaseCover
