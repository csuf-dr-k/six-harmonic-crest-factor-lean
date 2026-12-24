module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 95) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-32 / 15) false)
            (Tree.witness (-19 / 32) true)))
        (Tree.witness (-32 / 15) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 47) false)
            (Tree.split
              (Tree.witness (-192 / 85) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-192 / 89) false)))))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.witness (-50000000 / 18699419) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (-64 / 31) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 91) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-192 / 23) true))
                  (Tree.witness (-192 / 91) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (-64 / 29) false))
                  (Tree.witness (-1) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 7) true)
                    (Tree.witness (-107 / 192) true))
                  (Tree.witness (-64 / 29) false))
                (Tree.witness (-16 / 7) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 95) false)
            (Tree.split
              (Tree.witness (-24 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-96 / 43) false))
                (Tree.witness (-91 / 96) true))))
          (Tree.witness (-192 / 83) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 91) false)
              (Tree.witness (-31 / 32) true))
            (Tree.witness (-145 / 192) true))
          (Tree.split
            (Tree.witness (-192 / 85) false)
            (Tree.split
              (Tree.witness (-12 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-50000000 / 18699419) false))))))
        (Tree.witness (-192 / 85) false))))

private theorem cover2RRRRRLLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover2RRRRRLLLLLTree (by decide +kernel)

private def cover2RRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-16) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 7) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-50000000 / 18699419) false))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-89 / 96) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2RRRRRLLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRRRRLLLLRTree (by decide +kernel)


private theorem cover2RRRRRLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRRRLLLLL) (hr.symm ▸ cover2RRRRRLLLLR)

private def cover2RRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (-50000000 / 18699419) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-107 / 192) true))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-50000000 / 18699419) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-50000000 / 18699419) false)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2RRRRRLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover2RRRRRLLLRTree (by decide +kernel)


private theorem cover2RRRRRLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRRRRLLLL) (hr.symm ▸ cover2RRRRRLLLR)

private def cover2RRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-24 / 11) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 89) false)
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-192 / 79) false))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 13) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-89 / 96) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 79) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 32) true)
                      (Tree.witness (41 / 192) false))
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-47 / 48) true)))
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-50000000 / 18699419) false)))))
    (Tree.witness (-96 / 35) false))

private theorem cover2RRRRRLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover2RRRRRLLRTree (by decide +kernel)


private theorem cover2RRRRRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRRRRLLL) (hr.symm ▸ cover2RRRRRLLR)

private def cover2RRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 89) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 96) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (23 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.witness (-64 / 27) false))
                (Tree.witness (-27 / 32) true))
              (Tree.split
                (Tree.witness (61 / 64) false)
                (Tree.witness (-59 / 64) true)))))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 85) false)
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (89 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 96) false)
                (Tree.witness (-187 / 192) true))
              (Tree.split
                (Tree.witness (175 / 192) false)
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (83 / 96) false)
                (Tree.witness (-50000000 / 18699419) false))))))
      (Tree.witness (-50000000 / 18699419) false)))

private theorem cover2RRRRRLRLLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRRRRLRLLLLTree (by decide +kernel)

private def cover2RRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.witness (-175 / 192) true))
            (Tree.witness (-95 / 96) true)))
        (Tree.split
          (Tree.witness (-96 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-131 / 192) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-64 / 59) true)))))
                (Tree.witness (-50000000 / 18699419) false))))))
      (Tree.witness (-48 / 47) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (169 / 192) false)))
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (85 / 96) false))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (83 / 96) false))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (41 / 48) false)))
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (-12 / 11) true))
                      (Tree.witness (-24 / 23) true))))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-16 / 15) true)))))
      (Tree.witness (-1) true)))

private theorem cover2RRRRRLRLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRRRRLRLLLRTree (by decide +kernel)


private theorem cover2RRRRRLRLLL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRRRRLRLLLL) (hr.symm ▸ cover2RRRRRLRLLLR)

private def cover2RRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (181 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (167 / 192) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-185 / 192) true))
            (Tree.witness (-57 / 64) true))
          (Tree.witness (-50000000 / 18699419) false)))
      (Tree.split
        (Tree.witness (85 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.witness (-1) true))
            (Tree.witness (-169 / 192) true))
          (Tree.witness (-96 / 35) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-173 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.witness (-50000000 / 18699419) false)))
                (Tree.witness (167 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (-79 / 96) true))))
                (Tree.split
                  (Tree.witness (55 / 64) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-143 / 192) true))))))
            (Tree.witness (-143 / 192) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-47 / 48) true)
            (Tree.witness (-185 / 192) true))))))

private theorem cover2RRRRRLRLLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRRRRLRLLRTree (by decide +kernel)


private theorem cover2RRRRRLRLL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRRRLRLLL) (hr.symm ▸ cover2RRRRRLRLLR)

private def cover2RRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-96 / 35) false)))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 173) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (-192 / 169) true)))
                    (Tree.witness (-192 / 71) false))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 7) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (-192 / 71) false)
                        (Tree.witness (-50000000 / 38852541) true))))
                  (Tree.witness (-50000000 / 18699419) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-192 / 67) false)))
        (Tree.witness (-50000000 / 18699419) false))))

private theorem cover2RRRRRLRLRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover2RRRRRLRLRLTree (by decide +kernel)

private def cover2RRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 64) false)
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.witness (151 / 192) false)))
            (Tree.witness (145 / 192) false))
          (Tree.split
            (Tree.witness (-48 / 17) false)
            (Tree.witness (47 / 64) false)))
        (Tree.witness (-50000000 / 18699419) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.witness (-192 / 71) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.witness (19 / 24) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-192 / 71) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (157 / 192) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-64 / 57) true))
                          (Tree.witness (161 / 192) false)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (27 / 32) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-96 / 79) true))
                          (Tree.split
                            (Tree.witness (-115 / 192) true)
                            (Tree.witness (-50000000 / 38852541) true))))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-64 / 23) false))))
            (Tree.witness (-45 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-96 / 35) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-64 / 23) false))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-64 / 23) false))))

private theorem cover2RRRRRLRLRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover2RRRRRLRLRRTree (by decide +kernel)


private theorem cover2RRRRRLRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRRRLRLRL) (hr.symm ▸ cover2RRRRRLRLRR)


private theorem cover2RRRRRLRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRRRRLRLL) (hr.symm ▸ cover2RRRRRLRLR)

private def cover2RRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.witness (-1) true)))
    (Tree.witness (-50000000 / 18699419) false))

private theorem cover2RRRRRLRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover2RRRRRLRRTree (by decide +kernel)


private theorem cover2RRRRRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRRRRLRL) (hr.symm ▸ cover2RRRRRLRR)


private theorem cover2RRRRRL : Exterior true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRRRRLL) (hr.symm ▸ cover2RRRRRLR)

public theorem cover2RRRRRL_checked : Exterior true false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover2RRRRRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (24 / 5) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-8 / 3) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLRTree : Tree :=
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
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-8 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true))))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-8 / 3) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-29 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (141 / 256), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (141 / 256), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLRTree : Tree :=
  (Tree.witness (-8 / 3) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRLTree : Tree :=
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
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-8 / 3) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-8 / 3) true))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRRTree : Tree :=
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-50000000 / 38852541) false)))))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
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
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.witness (192 / 41) true))))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (15679283 / 100000000) false)))))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 41) true)))))
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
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
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-39 / 64) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLRTree : Tree :=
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
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (267 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (267 / 512), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRRTree : Tree :=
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
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-39 / 64) true)))))
                      (Tree.witness (5 / 32) false))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRLTree : Tree :=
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
        (Tree.witness (-59 / 96) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (29 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (29 / 192) false)))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.split
                          (Tree.witness (-119 / 192) true)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-119 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (29 / 192) false))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-119 / 192) true)))))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true))
        (Tree.witness (-119 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLR_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-29 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-192 / 71) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-119 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-5 / 8) true))
      (Tree.witness (-55 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-61 / 96) true)))))
            (Tree.witness (-61 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-61 / 96) true)))
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-96 / 73) false))))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (-5 / 8) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-7 / 24) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-121 / 192) true)))))
      (Tree.witness (-121 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLRTree : Tree :=
  (Tree.witness (-29 / 96) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-96 / 73) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-61 / 96) true)))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-121 / 192) true))))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-61 / 96) true))))))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-61 / 96) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (7 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (9 / 64) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-192 / 145) false)))
        (Tree.witness (13 / 96) false))
      (Tree.witness (-9 / 32) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-96 / 73) false)))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-61 / 96) true)))))
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-192 / 145) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-61 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRRTree : Tree :=
  (Tree.witness (-19 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 35) true)
          (Tree.witness (-119 / 192) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-61 / 192) true)))))
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-61 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-96 / 35) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-64 / 23) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (-192 / 145) false))))
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-59 / 192) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRL_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRRL
private def cover7LLRLRRRRLRRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 25) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.witness (19 / 192) false)))
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.witness (192 / 49) true)))
      (Tree.witness (192 / 127) false)))

private theorem cover7LLRLRRRRLRRRLLLRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (4) true))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-143 / 192) true))))))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.witness (4) true))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (-143 / 192) true))))
          (Tree.witness (-143 / 192) true))
        (Tree.witness (-73 / 96) true)))
    (Tree.split
      (Tree.witness (192 / 49) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 25) true)
                    (Tree.witness (-3 / 4) true))
                  (Tree.witness (-73 / 96) true)))
              (Tree.witness (64 / 17) true))))
        (Tree.witness (192 / 47) true))))

private theorem cover7LLRLRRRRLRRRLLLRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.witness (192 / 47) true))
        (Tree.witness (3 / 32) false))
      (Tree.witness (96 / 25) true))
    (Tree.split
      (Tree.witness (17 / 192) false)
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.witness (17 / 192) false))))

private theorem cover7LLRLRRRRLRRRLLLRRRRLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (11 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (11 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRRRRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-3 / 4) true)))
              (Tree.witness (19 / 192) false))
            (Tree.witness (-3 / 4) true))
          (Tree.witness (-73 / 96) true))
        (Tree.witness (-73 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 43) false)
                      (Tree.witness (-16 / 11) false))
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (64 / 43) false))))
          (Tree.witness (4) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.witness (19 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (-3 / 4) true)))
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-3 / 4) true)))))
          (Tree.witness (-71 / 96) true))))
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (192 / 127) false))
              (Tree.witness (3 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (192 / 133) false))
                  (Tree.witness (3 / 32) false))
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (64 / 43) false))))
              (Tree.witness (5 / 48) false)))
          (Tree.split
            (Tree.witness (64 / 17) true)
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (48 / 13) true)))))
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.witness (-49 / 64) true))))))

private theorem cover7LLRLRRRRLRRRLLLRRRRLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRRRRLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRRRRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (11 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (11 / 16), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRRRRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRRRRLLLR)

private def cover7LLRLRRRRLRRRLLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 49) true)
    (Tree.split
      (Tree.witness (192 / 49) true)
      (Tree.split
        (Tree.witness (-25 / 32) true)
        (Tree.witness (96 / 25) true))))

private theorem cover7LLRLRRRRLRRRLLLRRRRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRRRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRRRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (-1 / 16), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 16), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRRRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRRRRLLR)

private def cover7LLRLRRRRLRRRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (17 / 192) false)
      (Tree.split
        (Tree.witness (-3 / 4) true)
        (Tree.witness (5 / 64) false)))
    (Tree.witness (-149 / 192) true))

private theorem cover7LLRLRRRRLRRRLLLRRRRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRRRRLR)

private def cover7LLRLRRRRLRRRLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 127) false)
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 43) false)
                        (Tree.witness (17 / 192) false))
                      (Tree.witness (3 / 2) false))
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (-5 / 16) true))))
                (Tree.witness (48 / 13) true)))
            (Tree.witness (192 / 127) false))))
      (Tree.witness (4) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.witness (1 / 12) false))
            (Tree.witness (96 / 25) true))
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.witness (3 / 2) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 25) true)
                    (Tree.witness (3 / 32) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-71 / 96) true)
                      (Tree.witness (64 / 17) true))
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.witness (192 / 131) false))))
                (Tree.witness (96 / 25) true))
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (-49 / 64) true)))
            (Tree.split
              (Tree.witness (48 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.split
                    (Tree.witness (48 / 13) true)
                    (Tree.split
                      (Tree.witness (1 / 12) false)
                      (Tree.witness (-21 / 64) true))))
                (Tree.witness (96 / 25) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.split
                    (Tree.witness (48 / 13) true)
                    (Tree.witness (1 / 12) false))))
              (Tree.witness (7 / 96) false))
            (Tree.split
              (Tree.witness (192 / 131) false)
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (192 / 133) false))))))
      (Tree.witness (64 / 17) true)))

private theorem cover7LLRLRRRRLRRRLLLRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRRRRR)


private theorem cover7LLRLRRRRLRRRLLLRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRRRR)


private theorem cover7LLRLRRRRLRRRLLLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (5 / 8), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRRR)

public theorem cover7LLRLRRRRLRRRLLLRR_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRLLLRR

end CFM.Six.PhaseCover
