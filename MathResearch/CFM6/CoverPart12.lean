module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.witness (96 / 23) false)))
        (Tree.witness (-17 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.witness (71 / 192) false)
              (Tree.witness (-11 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 53) false)
                (Tree.witness (55 / 192) false))
              (Tree.split
                (Tree.witness (64 / 19) false)
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (-101 / 192) true))))
            (Tree.witness (32 / 9) false)))
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (1 / 3) false)
              (Tree.witness (-109 / 192) true))))))
    (Tree.split
      (Tree.witness (-101 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (-9 / 16) true)))
              (Tree.witness (-9 / 16) true))))
        (Tree.witness (-17 / 32) true))))

private theorem cover0RLRLRL : Exterior true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover0RLRLRLTree (by decide +kernel)

private def cover0RLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) false)
            (Tree.witness (-15 / 32) true))
          (Tree.witness (25000000 / 5300587) false))
        (Tree.witness (32 / 7) false))
      (Tree.split
        (Tree.witness (-91 / 192) true)
        (Tree.witness (-107 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) false)
                (Tree.split
                  (Tree.witness (37 / 96) false)
                  (Tree.witness (32 / 7) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 8) false)
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.witness (23 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) false)
                (Tree.witness (-15 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.witness (64 / 17) false))
                  (Tree.witness (64 / 15) false))
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (48 / 13) false)))))
          (Tree.witness (96 / 29) false))
        (Tree.witness (192 / 47) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.witness (-31 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (73 / 192) false)
                  (Tree.witness (48 / 11) false))
                (Tree.witness (67 / 192) false))
              (Tree.witness (23 / 64) false))
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (32 / 9) false))
                (Tree.witness (67 / 192) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) false)
                (Tree.witness (-113 / 192) true))
              (Tree.witness (19 / 64) false))
            (Tree.witness (-13 / 24) true))
          (Tree.witness (64 / 19) false)))))

private theorem cover0RLRLRRL : Exterior true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover0RLRLRRLTree (by decide +kernel)

private def cover0RLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 2) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.witness (32 / 9) false))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.split
                    (Tree.witness (-15 / 32) true)
                    (Tree.split
                      (Tree.witness (-49 / 96) true)
                      (Tree.split
                        (Tree.witness (4) false)
                        (Tree.witness (-47 / 96) true)))))
                (Tree.witness (-13 / 24) true))
              (Tree.witness (-101 / 192) true)))))
      (Tree.witness (-13 / 24) true))
    (Tree.witness (-13 / 24) true))

private theorem cover0RLRLRRRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover0RLRLRRRLTree (by decide +kernel)

private def cover0RLRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.witness (192 / 53) false))
        (Tree.witness (-91 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-23 / 48) true)))))
          (Tree.witness (-101 / 192) true))
        (Tree.witness (-49 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-96 / 5) true))
        (Tree.witness (-91 / 192) true))))

private theorem cover0RLRLRRRRLLL : Exterior true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover0RLRLRRRRLLLTree (by decide +kernel)

private def cover0RLRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 49) false)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.witness (-1 / 2) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.witness (64 / 15) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.witness (192 / 67) false))
          (Tree.witness (64 / 17) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-89 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-64 / 5) true))
                  (Tree.witness (-23 / 48) true))
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.witness (48 / 13) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (4) false)))
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-192 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-47 / 96) true)))))
          (Tree.witness (-17 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.witness (-96 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-95 / 192) true))
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-23 / 48) true))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.witness (64 / 21) false))))))

private theorem cover0RLRLRRRRLLR : Exterior true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover0RLRLRRRRLLRTree (by decide +kernel)


private theorem cover0RLRLRRRRLL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0RLRLRRRRLLL) (hr.symm ▸ cover0RLRLRRRRLLR)

private def cover0RLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 13) false)
      (Tree.split
        (Tree.witness (-55 / 96) true)
        (Tree.witness (-192 / 5) true)))
    (Tree.witness (32 / 9) false))

private theorem cover0RLRLRRRRLR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover0RLRLRRRRLRTree (by decide +kernel)


private theorem cover0RLRLRRRRL : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0RLRLRRRRLL) (hr.symm ▸ cover0RLRLRRRRLR)

private def cover0RLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-23 / 48) true)
    (Tree.witness (-53 / 96) true))

private theorem cover0RLRLRRRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover0RLRLRRRRRTree (by decide +kernel)


private theorem cover0RLRLRRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0RLRLRRRRL) (hr.symm ▸ cover0RLRLRRRRR)


private theorem cover0RLRLRRR : Exterior true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0RLRLRRRL) (hr.symm ▸ cover0RLRLRRRR)


private theorem cover0RLRLRR : Exterior true true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0RLRLRRL) (hr.symm ▸ cover0RLRLRRR)


private theorem cover0RLRLR : Exterior true true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0RLRLRL) (hr.symm ▸ cover0RLRLRR)

public theorem cover0RLRLR_checked : Exterior true true true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover0RLRLR
private def cover5LLRRRRRLLLRLRRLLLRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 35) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (-192 / 79) true))
              (Tree.witness (192 / 35) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-192 / 77) true)))
    (Tree.split
      (Tree.witness (96 / 17) true)
      (Tree.split
        (Tree.witness (192 / 35) true)
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-32 / 13) true))
              (Tree.witness (192 / 35) true)))
          (Tree.witness (192 / 35) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 13) true)
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 35) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-32 / 13) true))
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (16 / 3) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (31 / 192) false)))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (192 / 35) true))
              (Tree.witness (1 / 6) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 79) true)
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.witness (-192 / 79) true)))
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.witness (192 / 35) true))
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.witness (16 / 3) true)))
                (Tree.witness (16 / 3) true)))
            (Tree.witness (-192 / 77) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 77) true)
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (31 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.witness (16 / 3) true))
                  (Tree.split
                    (Tree.witness (-192 / 77) true)
                    (Tree.witness (16 / 3) true))))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (31 / 192) false))))
            (Tree.witness (-32 / 13) true))))
      (Tree.split
        (Tree.witness (-25 / 96) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 77) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (16 / 3) true))))
            (Tree.witness (192 / 35) true)))
        (Tree.witness (192 / 35) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.witness (-48 / 19) true))
            (Tree.witness (16 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (192 / 37) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 13) true)
                      (Tree.witness (-113 / 192) true))
                    (Tree.witness (-19 / 32) true))
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.witness (-48 / 19) true)
                      (Tree.witness (16 / 3) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 77) true)
                    (Tree.witness (-113 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 13) true)
                      (Tree.witness (192 / 37) true))
                    (Tree.split
                      (Tree.witness (-192 / 77) true)
                      (Tree.split
                        (Tree.witness (16 / 3) true)
                        (Tree.witness (-48 / 19) true)))))))
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (16 / 3) true))))))
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.witness (-48 / 19) true)
                      (Tree.witness (16 / 3) true)))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 35) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-32 / 13) true)))
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.witness (-192 / 77) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 19) true)
            (Tree.witness (31 / 192) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 77) true))
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (11 / 64) false)))
              (Tree.witness (16 / 3) true))
            (Tree.witness (1 / 6) false))
          (Tree.witness (192 / 37) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.witness (-48 / 19) true)
                    (Tree.witness (192 / 37) true))))))
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.witness (-192 / 77) true))
              (Tree.witness (16 / 3) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (16 / 3) true)))
                (Tree.witness (-192 / 77) true)))
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (16 / 3) true))
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-48 / 19) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.witness (192 / 37) true))))))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 64) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-25 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-32 / 13) true))))
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (-192 / 77) true)))))
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.witness (-47 / 192) true)
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (-192 / 77) true)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.witness (31 / 192) false)))
          (Tree.witness (192 / 35) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (16 / 3) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.witness (16 / 3) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (13 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (13 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (192 / 37) true))
          (Tree.witness (1 / 6) false))
        (Tree.witness (-192 / 77) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 35) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (16 / 3) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.witness (16 / 3) true))
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-113 / 192) true)))
            (Tree.witness (16 / 3) true))
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.witness (16 / 3) true))
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (192 / 37) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (31 / 192) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (16 / 3) true))
              (Tree.witness (31 / 192) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (5 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (5 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 37) true)
        (Tree.witness (-64 / 25) true))
      (Tree.witness (192 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.witness (192 / 37) true))
              (Tree.split
                (Tree.witness (-48 / 19) true)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.witness (-48 / 19) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (-49 / 192) true))))
      (Tree.split
        (Tree.witness (16 / 3) true)
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (192 / 37) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (5 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 6) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (1 / 6) false))
          (Tree.witness (-48 / 19) true))
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.witness (16 / 3) true))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (192 / 37) true)))
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (-48 / 19) true))
                  (Tree.witness (192 / 37) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-49 / 192) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (31 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (13 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 79) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-55 / 96) true))))
          (Tree.witness (192 / 37) true))
        (Tree.witness (-48 / 19) true))
      (Tree.witness (-32 / 13) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-37 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (16 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 77) true)
                      (Tree.split
                        (Tree.witness (-32 / 13) true)
                        (Tree.witness (16 / 3) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 77) true))
              (Tree.witness (192 / 37) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.witness (16 / 3) true))
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-192 / 77) true)
                      (Tree.split
                        (Tree.witness (-32 / 13) true)
                        (Tree.witness (-113 / 192) true)))))
                (Tree.witness (-19 / 32) true)))
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.witness (-19 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.witness (-192 / 77) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 77) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 19) true))
                (Tree.witness (-32 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 37) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (16 / 3) true)
                          (Tree.witness (-7 / 12) true))
                        (Tree.witness (-37 / 64) true)))
                    (Tree.witness (16 / 3) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (192 / 37) true))
                  (Tree.split
                    (Tree.witness (-7 / 12) true)
                    (Tree.split
                      (Tree.witness (-48 / 19) true)
                      (Tree.split
                        (Tree.witness (-192 / 77) true)
                        (Tree.witness (192 / 37) true))))))))))
      (Tree.witness (-48 / 19) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-48 / 19) true)))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 19) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRRLLTree : Tree :=
  (Tree.witness (-48 / 19) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRRLRLTree : Tree :=
  (Tree.witness (-32 / 13) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 19) true)
      (Tree.split
        (Tree.witness (-32 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 77) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 19) true)
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (16 / 3) true)))
              (Tree.witness (16 / 3) true))
            (Tree.witness (-64 / 25) true))
          (Tree.witness (-192 / 77) true)))
      (Tree.split
        (Tree.witness (-48 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 37) true)
                      (Tree.witness (-48 / 19) true))
                    (Tree.witness (-192 / 77) true))
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-19 / 32) true))))
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (-48 / 19) true))
                  (Tree.witness (192 / 37) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (-48 / 19) true)))
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 37) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-64 / 25) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 37) true)
                      (Tree.witness (-64 / 25) true))
                    (Tree.witness (-48 / 19) true))
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.witness (192 / 37) true)
                      (Tree.split
                        (Tree.witness (-64 / 25) true)
                        (Tree.witness (192 / 37) true))))))))
          (Tree.witness (-48 / 19) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 77) true)
      (Tree.witness (1 / 6) false))
    (Tree.split
      (Tree.witness (-64 / 25) true)
      (Tree.split
        (Tree.witness (-192 / 77) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-48 / 19) true)))
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-64 / 25) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-48 / 19) true)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-48 / 19) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRRTree : Tree :=
  (Tree.witness (-192 / 77) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-96 / 37) true))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (-49 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-48 / 19) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 19) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (96 / 19) true)))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-64 / 25) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-49 / 192) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (96 / 19) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-64 / 25) true)
                                  (Tree.split
                                    (Tree.witness (-1638027 / 6250000) true)
                                    (Tree.witness (96 / 19) true)))
                                (Tree.witness (-1638027 / 6250000) true))))))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-49 / 192) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-25 / 96) true)
                            (Tree.witness (-96 / 37) true))))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-64 / 25) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-64 / 25) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLLR)

public theorem cover5LLRRRRRLLLRLRRLLLRRRLL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRLL
private def cover5LLRRRRRRRLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 71) true)
      (Tree.witness (-1 / 3) true))
    (Tree.witness (-48 / 17) true))

private theorem cover5LLRRRRRRRLRLLLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-48 / 37) false))
            (Tree.split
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
                            (Tree.witness (-119 / 192) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (29 / 192) false))))
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-64 / 49) false)))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-17 / 64) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-64 / 49) false)))))
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-119 / 192) true)))
                    (Tree.witness (29 / 192) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-119 / 192) true)))
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (29 / 192) false)))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-59 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (29 / 192) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-119 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (73 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLLTree : Tree :=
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
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (29 / 192) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-185 / 512), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-185 / 512), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (32 / 7) true)))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (32 / 7) true)))
        (Tree.witness (-17 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-5 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-17 / 64) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLR : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-185 / 512), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-185 / 512), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-185 / 512), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-87 / 512), (-185 / 512), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRRTree : Tree :=
  (Tree.split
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
          (Tree.witness (-119 / 192) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.witness (29 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (29 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (29 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-17 / 64) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-64 / 49) false))))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (29 / 192) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (-17 / 64) true))
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true)))))))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-64 / 49) false)))
                (Tree.witness (29 / 192) false))))))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (29 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-119 / 192) true)))))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true))))))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-5 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true))))
    (Tree.split
      (Tree.witness (-5 / 8) true)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.witness (29 / 192) false)))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-59 / 96) true)))
        (Tree.witness (29 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (29 / 192) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-119 / 192) true))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-119 / 192) true)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-119 / 192) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-119 / 192) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRRTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (7 / 48) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (7 / 48) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLR_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLRLR
private def cover7LRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 96) false)
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (169 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (57 / 64) false)
                    (Tree.witness (-3 / 16) true))
                  (Tree.witness (48) true)))
              (Tree.witness (7 / 8) false))
            (Tree.split
              (Tree.split
                (Tree.witness (24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (173 / 192) false)
                    (Tree.witness (-19 / 96) true))
                  (Tree.witness (32) true)))
              (Tree.witness (43 / 48) false))))
        (Tree.witness (48) true)))
    (Tree.split
      (Tree.witness (163 / 192) false)
      (Tree.witness (163 / 192) false)))

private theorem cover7LRLRLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover7LRLRLLTree (by decide +kernel)

private def cover7LRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96) true)
    (Tree.split
      (Tree.witness (64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 77) false)
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (-163 / 192) true))))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (5 / 24) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 32) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (179 / 192) false)))))
          (Tree.witness (-192 / 71) false)))))

private theorem cover7LRLRLRLLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover7LRLRLRLLLLTree (by decide +kernel)

private def cover7LRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.witness (192 / 7) true))
                (Tree.witness (-7 / 8) true))))
          (Tree.witness (-48) true))
        (Tree.witness (96 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (-167 / 192) true))
          (Tree.witness (53 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 48) false)
            (Tree.split
              (Tree.witness (96 / 5) true)
              (Tree.split
                (Tree.witness (192 / 11) true)
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (12) true)))))
          (Tree.witness (48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-7 / 8) true))
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (192 / 5) true)
                (Tree.witness (-85 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (1 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 48) true)
          (Tree.split
            (Tree.witness (192) true)
            (Tree.witness (-161 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.witness (85 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.witness (17 / 96) false))
                (Tree.witness (-85 / 96) true)))
            (Tree.witness (-175 / 192) true))
          (Tree.split
            (Tree.witness (48) true)
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.witness (-29 / 32) true))))))))

private theorem cover7LRLRLRLLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover7LRLRLRLLLRTree (by decide +kernel)


private theorem cover7LRLRLRLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7LRLRLRLLLL) (hr.symm ▸ cover7LRLRLRLLLR)

private def cover7LRLRLRLLRTree : Tree :=
  (Tree.witness (192 / 5) true)

private theorem cover7LRLRLRLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover7LRLRLRLLRTree (by decide +kernel)


private theorem cover7LRLRLRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LRLRLRLLL) (hr.symm ▸ cover7LRLRLRLLR)

private def cover7LRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192) true)
        (Tree.split
          (Tree.witness (15 / 16) false)
          (Tree.witness (-192) true)))
      (Tree.witness (29 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 24) false)
          (Tree.witness (-192) true))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (17 / 96) false))
            (Tree.witness (35 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (179 / 192) false)
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (15 / 16) false)))
            (Tree.split
              (Tree.witness (11 / 12) false)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (59 / 64) false))))
          (Tree.witness (192 / 5) true))
        (Tree.split
          (Tree.witness (179 / 192) false)
          (Tree.split
            (Tree.witness (185 / 192) false)
            (Tree.split
              (Tree.witness (7 / 8) false)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (7 / 8) false))))))))

private theorem cover7LRLRLRLRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover7LRLRLRLRLLTree (by decide +kernel)

private def cover7LRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 5) true)
            (Tree.witness (-35 / 192) true))
          (Tree.witness (48) true))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (64 / 5) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (85 / 96) false)
            (Tree.witness (-1 / 6) true))
          (Tree.witness (24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (83 / 96) false)
            (Tree.witness (-37 / 192) true))
          (Tree.witness (161 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (192 / 5) true)
            (Tree.split
              (Tree.witness (24) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (7 / 8) false))
              (Tree.witness (35 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 13) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (-31 / 192) true)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-173 / 192) true))))
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.witness (16) true)
              (Tree.split
                (Tree.witness (12) true)
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (16) true)))))))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (41 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (79 / 96) false))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover7LRLRLRLRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover7LRLRLRLRLRTree (by decide +kernel)


private theorem cover7LRLRLRLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7LRLRLRLRLL) (hr.symm ▸ cover7LRLRLRLRLR)

private def cover7LRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (32) true)
    (Tree.witness (64 / 5) true))

private theorem cover7LRLRLRLRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover7LRLRLRLRRTree (by decide +kernel)


private theorem cover7LRLRLRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LRLRLRLRL) (hr.symm ▸ cover7LRLRLRLRR)


private theorem cover7LRLRLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LRLRLRLL) (hr.symm ▸ cover7LRLRLRLR)

private def cover7LRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (167 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 12) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (11 / 12) false)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (85 / 96) false)))
      (Tree.split
        (Tree.witness (53 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-181 / 192) true)
              (Tree.witness (79 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (163 / 192) false)
                  (Tree.witness (-91 / 96) true))
                (Tree.witness (-191 / 192) true))
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.split
                  (Tree.witness (25 / 32) false)
                  (Tree.witness (-31 / 32) true)))))
          (Tree.split
            (Tree.witness (79 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.witness (-1) true))
              (Tree.witness (51 / 64) false))))))
    (Tree.split
      (Tree.witness (-32 / 11) false)
      (Tree.split
        (Tree.witness (37 / 48) false)
        (Tree.split
          (Tree.witness (96 / 5) true)
          (Tree.witness (37 / 48) false)))))

private theorem cover7LRLRLRRL : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover7LRLRLRRLTree (by decide +kernel)

private def cover7LRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (175 / 192) false)
      (Tree.split
        (Tree.witness (5 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (57 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 96) true)
                      (Tree.witness (-31 / 192) true))
                    (Tree.witness (79 / 96) false))
                  (Tree.witness (-23 / 24) true)))
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.split
                  (Tree.witness (19 / 24) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-187 / 192) true)
                        (Tree.witness (77 / 96) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (157 / 192) false)
                          (Tree.witness (-95 / 96) true))
                        (Tree.witness (77 / 96) false)))
                    (Tree.witness (51 / 64) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (83 / 96) false)
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (5 / 6) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.split
                  (Tree.witness (-29 / 192) true)
                  (Tree.witness (-1) true)))
              (Tree.witness (77 / 96) false))
            (Tree.witness (5 / 6) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 32) false)
        (Tree.witness (-192 / 65) false))
      (Tree.split
        (Tree.witness (19 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (16) true)
            (Tree.split
              (Tree.witness (79 / 96) false)
              (Tree.witness (192 / 13) true)))
          (Tree.witness (51 / 64) false)))))

private theorem cover7LRLRLRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover7LRLRLRRRTree (by decide +kernel)


private theorem cover7LRLRLRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LRLRLRRL) (hr.symm ▸ cover7LRLRLRRR)


private theorem cover7LRLRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LRLRLRL) (hr.symm ▸ cover7LRLRLRR)


private theorem cover7LRLRL : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LRLRLL) (hr.symm ▸ cover7LRLRLR)

public theorem cover7LRLRL_checked : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover7LRLRL

end CFM.Six.PhaseCover
