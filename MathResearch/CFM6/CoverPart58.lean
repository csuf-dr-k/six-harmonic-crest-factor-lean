module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 77) false)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.witness (24 / 19) false)))
      (Tree.witness (-1 / 2) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 79) false)
              (Tree.witness (-41 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (192 / 155) false))
                  (Tree.split
                    (Tree.witness (-7 / 16) true)
                    (Tree.split
                      (Tree.witness (192 / 155) false)
                      (Tree.split
                        (Tree.witness (96 / 77) false)
                        (Tree.witness (-19 / 48) true)))))
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-27 / 64) true)))))
      (Tree.witness (-47 / 96) true)))

private theorem cover2RRLLLLLLRRLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLLRRLLLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-89 / 192) true)
    (Tree.split
      (Tree.witness (24 / 19) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (-9 / 16) true))))
              (Tree.witness (64 / 51) false)))
          (Tree.witness (-17 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (-192 / 109) false))
              (Tree.witness (96 / 77) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-83 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 48) true)
                    (Tree.witness (-97 / 192) true))
                  (Tree.split
                    (Tree.witness (-96 / 55) false)
                    (Tree.witness (-23 / 48) true))))
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (32 / 25) false))
                  (Tree.split
                    (Tree.witness (-175 / 192) true)
                    (Tree.witness (192 / 155) false))))))
          (Tree.witness (-91 / 192) true)))))

private theorem cover2RRLLLLLLRRLLRLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRLLRLLLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-15 / 32) true)
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.split
                  (Tree.witness (-175 / 192) true)
                  (Tree.witness (-49 / 96) true))))))
        (Tree.witness (-13 / 24) true))))

private theorem cover2RRLLLLLLRRLLRLLRL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover2RRLLLLLLRRLLRLLRLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 49) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-103 / 192) true))))
          (Tree.witness (192 / 149) false)))
      (Tree.witness (-101 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.witness (192 / 155) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-57 / 64) true))
                (Tree.witness (-31 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-173 / 192) true))
                (Tree.witness (-15 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 48) true)
                (Tree.witness (-47 / 96) true))
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (-91 / 192) true))))
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.witness (-57 / 64) true))))
      (Tree.witness (-91 / 192) true)))

private theorem cover2RRLLLLLLRRLLRLLRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRLLRLLRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.witness (-107 / 192) true)))
            (Tree.witness (-41 / 48) true))
          (Tree.witness (-55 / 64) true))
        (Tree.witness (-83 / 96) true))
      (Tree.witness (-7 / 12) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (-97 / 192) true))
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (-31 / 64) true)))
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.witness (-91 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (96 / 77) false)))
            (Tree.witness (-29 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (-15 / 32) true)))
            (Tree.witness (-29 / 32) true))
          (Tree.witness (-59 / 64) true)))
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.split
              (Tree.witness (-157 / 192) true)
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.witness (-53 / 96) true))))))))

private theorem cover2RRLLLLLLRRLLRLLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRLLRLLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLLRLLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRLLRLLRRL) (hr.symm ▸ cover2RRLLLLLLRRLLRLLRRR)


private theorem cover2RRLLLLLLRRLLRLLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRLLRLLRL) (hr.symm ▸ cover2RRLLLLLLRRLLRLLRR)


private theorem cover2RRLLLLLLRRLLRLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRLLRLLL) (hr.symm ▸ cover2RRLLLLLLRRLLRLLR)

private def cover2RRLLLLLLRRLLRLRTree : Tree :=
  (Tree.witness (-17 / 32) true)

private theorem cover2RRLLLLLLRRLLRLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLLRRLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRLLRLL) (hr.symm ▸ cover2RRLLLLLLRRLLRLR)

private def cover2RRLLLLLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 24) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 79) false)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.witness (-79 / 192) true)))))
          (Tree.witness (-91 / 192) true))
        (Tree.witness (-83 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 13) false)
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.witness (-16 / 9) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (-96 / 53) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 157) false)
                      (Tree.witness (-29 / 32) true))
                    (Tree.witness (64 / 51) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24 / 13) false)
                      (Tree.split
                        (Tree.witness (-27 / 64) true)
                        (Tree.witness (-15 / 16) true)))
                    (Tree.witness (-7 / 16) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 12) true)
                    (Tree.split
                      (Tree.witness (-96 / 53) false)
                      (Tree.split
                        (Tree.witness (-85 / 192) true)
                        (Tree.witness (-11 / 12) true))))
                  (Tree.witness (-24 / 13) false)))))
          (Tree.witness (-89 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (-192 / 103) false))))
          (Tree.witness (-15 / 32) true)))))

private theorem cover2RRLLLLLLRRLLRRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRLLRRLLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 24) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-47 / 96) true))
                (Tree.witness (-85 / 192) true)))))
        (Tree.witness (-49 / 96) true))
      (Tree.witness (-29 / 64) true)))

private theorem cover2RRLLLLLLRRLLRRLRL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover2RRLLLLLLRRLLRRLRLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 53) false)
                  (Tree.witness (-15 / 16) true))
                (Tree.witness (-41 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-91 / 96) true))
                (Tree.witness (-85 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (-15 / 32) true))
              (Tree.witness (-41 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (64 / 51) false))
              (Tree.split
                (Tree.witness (-61 / 64) true)
                (Tree.witness (-83 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.witness (-181 / 192) true)))
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.witness (-61 / 64) true)))))))
      (Tree.witness (-15 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.witness (-1 / 192) false))
      (Tree.witness (-15 / 32) true)))

private theorem cover2RRLLLLLLRRLLRRLRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRLLRRLRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.witness (-11 / 12) true))
                (Tree.witness (-91 / 192) true))
              (Tree.witness (-83 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (-89 / 192) true))
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.witness (-89 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.witness (-175 / 192) true)))
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.witness (-91 / 96) true)))))
            (Tree.witness (-175 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.witness (-89 / 192) true))
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (-89 / 192) true)))
            (Tree.witness (-59 / 64) true))
          (Tree.witness (-181 / 192) true)))
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (-33 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-61 / 64) true))
                (Tree.witness (-97 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (-85 / 192) true))
              (Tree.witness (-41 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (-13 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (-29 / 64) true))
              (Tree.witness (-83 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 64) true)
              (Tree.witness (-79 / 192) true))
            (Tree.witness (-47 / 48) true))))
      (Tree.witness (-29 / 64) true)))

private theorem cover2RRLLLLLLRRLLRRLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRLLRRLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLLRRLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRLLRRLRRL) (hr.symm ▸ cover2RRLLLLLLRRLLRRLRRR)


private theorem cover2RRLLLLLLRRLLRRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRLLRRLRL) (hr.symm ▸ cover2RRLLLLLLRRLLRRLRR)


private theorem cover2RRLLLLLLRRLLRRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRLLRRLL) (hr.symm ▸ cover2RRLLLLLLRRLLRRLR)

private def cover2RRLLLLLLRRLLRRRTree : Tree :=
  (Tree.witness (-97 / 192) true)

private theorem cover2RRLLLLLLRRLLRRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLLRRLLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLLRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRLLRRL) (hr.symm ▸ cover2RRLLLLLLRRLLRRR)


private theorem cover2RRLLLLLLRRLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRRLLRL) (hr.symm ▸ cover2RRLLLLLLRRLLRR)


private theorem cover2RRLLLLLLRRLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRLLL) (hr.symm ▸ cover2RRLLLLLLRRLLR)

private def cover2RRLLLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 71) true)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 79) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 13) false)
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (-1) true)))
                (Tree.witness (-13 / 32) true)))
            (Tree.split
              (Tree.witness (192 / 157) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (32 / 27) false))
                  (Tree.split
                    (Tree.witness (-1 / 192) false)
                    (Tree.witness (-1) true)))
                (Tree.witness (192 / 157) false))))
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.witness (192 / 67) true)
              (Tree.split
                (Tree.witness (-95 / 96) true)
                (Tree.witness (96 / 37) true))))))
      (Tree.witness (32 / 25) false)))

private theorem cover2RRLLLLLLRRLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RRLLLLLLRRLRLTree (by decide +kernel)

private def cover2RRLLLLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 17) true)
          (Tree.split
            (Tree.witness (48 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 151) false)
                    (Tree.witness (-43 / 48) true))
                  (Tree.witness (-43 / 48) true)))
              (Tree.witness (192 / 73) true))))
        (Tree.witness (32 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 67) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.witness (-175 / 192) true))
              (Tree.witness (192 / 71) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.witness (48 / 37) false))
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.witness (192 / 157) false))))
        (Tree.witness (192 / 71) true)))
    (Tree.witness (192 / 149) false))

private theorem cover2RRLLLLLLRRLRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLLLLLLRRLRRLTree (by decide +kernel)

private def cover2RRLLLLLLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 13) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 27) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.witness (-5 / 12) true)))
              (Tree.witness (8 / 7) false)))
          (Tree.witness (16 / 13) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 41) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 13) false)
                  (Tree.split
                    (Tree.witness (-179 / 192) true)
                    (Tree.witness (192 / 155) false)))
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 24) true)
                    (Tree.split
                      (Tree.witness (-24 / 13) false)
                      (Tree.witness (-91 / 96) true)))))
              (Tree.split
                (Tree.witness (64 / 53) false)
                (Tree.witness (-91 / 96) true))))
          (Tree.witness (192 / 155) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 161) false)
                  (Tree.witness (-79 / 192) true))
                (Tree.witness (-24 / 13) false))
              (Tree.split
                (Tree.witness (48 / 41) false)
                (Tree.witness (-32 / 17) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 64) true)
                        (Tree.witness (-185 / 192) true))
                      (Tree.witness (-31 / 32) true))
                    (Tree.witness (32 / 27) false))
                  (Tree.witness (-77 / 192) true))
                (Tree.witness (-192 / 101) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 48) true)
                    (Tree.witness (96 / 79) false))
                  (Tree.split
                    (Tree.witness (-63 / 64) true)
                    (Tree.witness (64 / 55) false)))
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-48 / 25) false)
                      (Tree.witness (-1) true)))))))
          (Tree.split
            (Tree.witness (6 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 161) false)
                  (Tree.witness (-43 / 96) true)))
              (Tree.witness (48 / 41) false))))))
    (Tree.split
      (Tree.witness (32 / 27) false)
      (Tree.split
        (Tree.witness (48 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (8 / 7) false)
            (Tree.witness (-47 / 48) true))
          (Tree.witness (192 / 161) false)))))

private theorem cover2RRLLLLLLRRLRRRLL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLLLLLLRRLRRRLLTree (by decide +kernel)

private def cover2RRLLLLLLRRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.witness (16 / 13) false)
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.witness (192 / 155) false))))
          (Tree.witness (64 / 53) false))
        (Tree.witness (-181 / 192) true))
      (Tree.witness (96 / 77) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-63 / 64) true))
                (Tree.witness (-27 / 64) true))
              (Tree.witness (-5 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.witness (-19 / 48) true))
              (Tree.witness (-77 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (6 / 5) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-13 / 32) true)))
            (Tree.witness (-47 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 32) true)
              (Tree.witness (-19 / 48) true))
            (Tree.witness (-95 / 96) true))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.witness (32 / 27) false)
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.witness (64 / 55) false)))))

private theorem cover2RRLLLLLLRRLRRRLRLL : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRLRRRLRLLTree (by decide +kernel)

private def cover2RRLLLLLLRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-15 / 16) true)
      (Tree.split
        (Tree.witness (48 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 27) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.witness (192 / 155) false))
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.witness (192 / 161) false))))
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.witness (-61 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.witness (-187 / 192) true))
                  (Tree.witness (-47 / 48) true)))
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (-5 / 12) true)))
            (Tree.witness (-47 / 48) true))
          (Tree.witness (-191 / 192) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.witness (192 / 163) false))
                  (Tree.witness (-61 / 64) true))
                (Tree.witness (-91 / 192) true))
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.witness (48 / 41) false)
            (Tree.split
              (Tree.witness (64 / 55) false)
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.witness (192 / 163) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (-15 / 32) true))
              (Tree.witness (-7 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.witness (-43 / 96) true))
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (-89 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 55) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 163) false)))
            (Tree.witness (-63 / 64) true))))))

private theorem cover2RRLLLLLLRRLRRRLRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover2RRLLLLLLRRLRRRLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLRRRLRL : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRLRRRLRLL) (hr.symm ▸ cover2RRLLLLLLRRLRRRLRLR)

private def cover2RRLLLLLLRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 73) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (192 / 161) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-191 / 192) true)
        (Tree.witness (32 / 27) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (192 / 169) false)
          (Tree.witness (-1) true)))))

private theorem cover2RRLLLLLLRRLRRRLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover2RRLLLLLLRRLRRRLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLRRRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRLRRRLRL) (hr.symm ▸ cover2RRLLLLLLRRLRRRLRR)


private theorem cover2RRLLLLLLRRLRRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRRLRRRLL) (hr.symm ▸ cover2RRLLLLLLRRLRRRLR)

private def cover2RRLLLLLLRRLRRRRTree : Tree :=
  (Tree.witness (192 / 167) false)

private theorem cover2RRLLLLLLRRLRRRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover2RRLLLLLLRRLRRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRRLRRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRRLRRRL) (hr.symm ▸ cover2RRLLLLLLRRLRRRR)


private theorem cover2RRLLLLLLRRLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRRLRRL) (hr.symm ▸ cover2RRLLLLLLRRLRRR)


private theorem cover2RRLLLLLLRRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRRLRL) (hr.symm ▸ cover2RRLLLLLLRRLRR)


private theorem cover2RRLLLLLLRRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRRLL) (hr.symm ▸ cover2RRLLLLLLRRLR)

public theorem cover2RRLLLLLLRRL_checked : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := cover2RRLLLLLLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      Tree.localLeaf
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                Tree.localLeaf
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                Tree.localLeaf
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-1638027 / 6250000) true))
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
              (Tree.split
                Tree.localLeaf
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                Tree.localLeaf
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
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            Tree.localLeaf
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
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
              (Tree.witness (-1638027 / 6250000) true)))))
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        Tree.localLeaf
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              Tree.localLeaf
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              Tree.localLeaf
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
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
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 18699419) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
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
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      Tree.localLeaf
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
            (Tree.witness (-50000000 / 18699419) true))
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-50000000 / 18699419) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (15679283 / 100000000) false))))))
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
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        Tree.localLeaf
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
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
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
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-7 / 24) true))
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (192 / 43) true)))))
            (Tree.witness (-192 / 145) false)))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-64 / 49) false)))
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-192 / 145) false)))))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 145) false)
                          (Tree.witness (-29 / 96) true))
                        (Tree.split
                          (Tree.witness (-192 / 145) false)
                          (Tree.witness (-19 / 64) true)))
                      (Tree.witness (-96 / 73) false))))))
            (Tree.witness (-64 / 49) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRR
private def cover5LLRRRRRRRLRLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-33 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-73 / 192) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-5 / 12) true)))
          (Tree.witness (-25 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-73 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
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
                          (Tree.witness (-96 / 35) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96 / 35) true)
                          (Tree.witness (-61 / 96) true))
                        (Tree.witness (-31 / 48) true))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRRRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-3 / 8) true))
            (Tree.split
              (Tree.witness (-48 / 17) true)
              (Tree.witness (-17 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-31 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-17 / 48) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-31 / 96) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-71 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.witness (-192 / 67) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-5 / 16) true))
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-59 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-127 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-59 / 192) true)))
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-2 / 3) true)))
          (Tree.witness (-5 / 16) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-31 / 48) true)))
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-125 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-65 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (11 / 96) false))
          (Tree.witness (-21 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1 / 3) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-31 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-127 / 192) true)))))
      (Tree.witness (-21 / 32) true)))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLLLRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRRRRRRLLLRRTree : Tree :=
  (Tree.witness (-65 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRRRRRRLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 23) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-3 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 35) true)
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.witness (-121 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-71 / 192) true)))))
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-71 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-21 / 64) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-61 / 192) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-31 / 96) true))
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.witness (-61 / 192) true))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-5 / 16) true))
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-59 / 192) true)))
                  (Tree.witness (-125 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-31 / 96) true))
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-31 / 96) true)))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-127 / 192) true)))))
        (Tree.witness (-125 / 192) true))
      (Tree.witness (-21 / 32) true))
    (Tree.witness (-127 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (-23 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-67 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.witness (-1 / 3) true))))
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-125 / 192) true)))
            (Tree.witness (-1 / 3) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-67 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-21 / 64) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-21 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-3 / 8) true))
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.witness (-17 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-67 / 192) true))
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.witness (-21 / 64) true)))
        (Tree.witness (-41 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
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
                (Tree.witness (-3 / 8) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-17 / 48) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-61 / 96) true))))

private theorem cover5LLRRRRRRRLRLLLRRRRRRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRRRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRRRRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-67 / 192) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-35 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-21 / 64) true))
                  (Tree.witness (11 / 96) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-127 / 192) true))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (-125 / 192) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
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
                    (Tree.witness (-71 / 192) true))
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-67 / 192) true)))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-21 / 32) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRRRRRRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRRRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRRRR
private def cover7RLRLRLRRRTree : Tree :=
  (Tree.witness (13 / 192) false)

private theorem cover7RLRLRLRRR : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover7RLRLRLRRRTree (by decide +kernel)

public theorem cover7RLRLRLRRR_checked : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := cover7RLRLRLRRR
private def cover7RLRLRRTree : Tree :=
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
                (Tree.witness (-192 / 7) false))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 5) false))
        (Tree.witness (11 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 109) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (5 / 192) false)))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (11 / 192) false)))

private theorem cover7RLRLRR : Exterior false false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover7RLRLRRTree (by decide +kernel)

public theorem cover7RLRLRR_checked : Exterior false false false (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover7RLRLRR

end CFM.Six.PhaseCover
