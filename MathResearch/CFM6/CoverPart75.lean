module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (6) false)
              (Tree.witness (-192 / 25) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (192 / 35) false)))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (192 / 31) false)
            (Tree.witness (-1) true)))
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) false)
                (Tree.witness (-49 / 96) true))
              (Tree.witness (-96 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) false)))
                (Tree.split
                  (Tree.witness (-96 / 41) false)
                  (Tree.witness (-7 / 12) true)))
              (Tree.witness (-96 / 43) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) false)
                (Tree.split
                  (Tree.witness (-32 / 31) true)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (-48 / 47) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (-83 / 96) true))
      (Tree.split
        (Tree.witness (-192 / 83) false)
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (-50000000 / 18699419) false)))))))

private theorem cover2RRRRRRLLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRRRRRLLLLLLTree (by decide +kernel)

private def cover2RRRRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-173 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-12 / 5) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-32 / 31) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.witness (-32 / 13) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-64 / 63) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-32 / 13) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.split
                  (Tree.witness (-24 / 23) true)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.witness (-12 / 5) false)))

private theorem cover2RRRRRRLLLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover2RRRRRRLLLLLRTree (by decide +kernel)


private theorem cover2RRRRRRLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRRRRRLLLLLL) (hr.symm ▸ cover2RRRRRRLLLLLR)

private def cover2RRRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 13) false)
      (Tree.split
        (Tree.witness (-185 / 192) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (25000000 / 5300587) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 32) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (25000000 / 5300587) false)))
      (Tree.witness (-1) true)))

private theorem cover2RRRRRRLLLLR : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover2RRRRRRLLLLRTree (by decide +kernel)


private theorem cover2RRRRRRLLLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRRRRRLLLLL) (hr.symm ▸ cover2RRRRRRLLLLR)

private def cover2RRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-61 / 96) true)
      (Tree.witness (-73 / 96) true))
    (Tree.split
      (Tree.witness (192 / 43) false)
      (Tree.split
        (Tree.witness (-23 / 32) true)
        (Tree.witness (-181 / 192) true))))

private theorem cover2RRRRRRLLLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover2RRRRRRLLLRTree (by decide +kernel)


private theorem cover2RRRRRRLLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRRRRLLLL) (hr.symm ▸ cover2RRRRRRLLLR)

private def cover2RRRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 7) false)
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (-17 / 32) true)))
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.witness (-64 / 27) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) false)
                      (Tree.witness (-24 / 23) true))
                    (Tree.witness (25000000 / 5300587) false))
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.witness (-91 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 192) false)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (-25 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-64 / 27) false)
                    (Tree.witness (25000000 / 5300587) false)))
                (Tree.split
                  (Tree.witness (-23 / 192) false)
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.witness (-35 / 64) true)
                      (Tree.witness (-23 / 192) false))))))))
        (Tree.witness (-37 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.witness (-25 / 192) false)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 27) false)
                (Tree.split
                  (Tree.witness (-96 / 91) true)
                  (Tree.witness (-192 / 19) true)))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 17) true)
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.witness (-192 / 17) true)
            (Tree.witness (-50000000 / 18699419) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 7) true)
                  (Tree.witness (-103 / 192) true))
                (Tree.witness (-33 / 64) true))
              (Tree.witness (-32 / 13) false))
            (Tree.witness (-192 / 77) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.witness (192 / 49) false)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (-50000000 / 18699419) false)))))))

private theorem cover2RRRRRRLLRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRRRRRLLRLLLTree (by decide +kernel)

private def cover2RRRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 48) false)
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-192 / 77) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 64) false)
              (Tree.witness (-96 / 91) true))
            (Tree.witness (-192 / 179) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 19) false)
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.witness (-50000000 / 18699419) false)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-192 / 179) true))
                    (Tree.witness (-32 / 29) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-55 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (-16 / 15) true)))
                (Tree.witness (-192 / 71) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (-29 / 192) false)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (-7 / 48) false))
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 17) false)
                (Tree.witness (-7 / 12) true)))))))
    (Tree.witness (-50000000 / 18699419) false))

private theorem cover2RRRRRRLLRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRRRRRLLRLLRTree (by decide +kernel)


private theorem cover2RRRRRRLLRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRRRRRLLRLLL) (hr.symm ▸ cover2RRRRRRLLRLLR)

private def cover2RRRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) false)
            (Tree.split
              (Tree.witness (-1 / 8) false)
              (Tree.split
                (Tree.witness (-16 / 15) true)
                (Tree.witness (-23 / 192) false))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (-32 / 29) true))))
        (Tree.witness (25000000 / 5300587) false))
      (Tree.split
        (Tree.witness (-1 / 8) false)
        (Tree.witness (-9 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 179) true)
                (Tree.split
                  (Tree.witness (-192 / 187) true)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (-192 / 185) true))
            (Tree.witness (-48 / 47) true))
          (Tree.witness (-192 / 173) true))
        (Tree.witness (48 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 64) false)
                  (Tree.witness (192 / 43) false))
                (Tree.witness (-7 / 64) false))
              (Tree.witness (-8 / 7) true))
            (Tree.witness (-96 / 85) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) false)
                (Tree.witness (-13 / 96) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) false)
            (Tree.split
              (Tree.witness (192 / 47) false)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (96 / 23) false)))))

private theorem cover2RRRRRRLLRLRL : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRRRRRLLRLRLTree (by decide +kernel)

private def cover2RRRRRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 83) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.witness (-9 / 64) false))
              (Tree.witness (-192 / 169) true)))
          (Tree.witness (25000000 / 5300587) false)))
      (Tree.split
        (Tree.witness (-5 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 32) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-115 / 192) true)))
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (192 / 47) false))
                (Tree.witness (-17 / 96) false))))
          (Tree.witness (-5 / 32) false))))
    (Tree.split
      (Tree.witness (-48 / 43) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (64 / 15) false))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (48 / 11) false)))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-50000000 / 38852541) true))))))

private theorem cover2RRRRRRLLRLRR : Exterior true false true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover2RRRRRRLLRLRRTree (by decide +kernel)


private theorem cover2RRRRRRLLRLR : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRRRRRLLRLRL) (hr.symm ▸ cover2RRRRRRLLRLRR)


private theorem cover2RRRRRRLLRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRRRRRLLRLL) (hr.symm ▸ cover2RRRRRRLLRLR)

private def cover2RRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-121 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (4) false)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.witness (-13 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 71) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-64 / 23) false)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (64 / 15) false)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (192 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4) false)
                (Tree.split
                  (Tree.witness (192 / 49) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.witness (192 / 47) false))
            (Tree.witness (-47 / 64) true))))))

private theorem cover2RRRRRRLLRR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover2RRRRRRLLRRTree (by decide +kernel)


private theorem cover2RRRRRRLLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRRRRLLRL) (hr.symm ▸ cover2RRRRRRLLRR)


private theorem cover2RRRRRRLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRRRRRLLL) (hr.symm ▸ cover2RRRRRRLLR)

private def cover2RRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 32) true)
              (Tree.split
                (Tree.witness (-192 / 11) true)
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.witness (4) false))))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 5) true)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.split
                    (Tree.witness (-64 / 3) true)
                    (Tree.witness (-1) true))))))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (64 / 15) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 25) false))))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 163) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-192 / 71) false)
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.witness (-50000000 / 18699419) false)))))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.witness (-50000000 / 18699419) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.witness (-192 / 71) false))
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (64 / 17) false))
              (Tree.split
                (Tree.witness (-96 / 35) false)
                (Tree.witness (32 / 9) false)))
            (Tree.witness (-50000000 / 38852541) true))))))

private theorem cover2RRRRRRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover2RRRRRRLRTree (by decide +kernel)


private theorem cover2RRRRRRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRRRRRLL) (hr.symm ▸ cover2RRRRRRLR)

private def cover2RRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (-192 / 191) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1) true))
                  (Tree.witness (-64 / 61) true))
                (Tree.witness (-192 / 181) true))))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.witness (192 / 43) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-12 / 11) true))
                          (Tree.witness (-24 / 23) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (-96 / 91) true)
                        (Tree.witness (-137 / 192) true)))
                    (Tree.witness (-1) true)))
                (Tree.witness (48 / 11) false))
              (Tree.witness (-155 / 192) true)))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (32 / 7) false))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (32 / 7) false))
          (Tree.witness (-1) true)))))

private theorem cover2RRRRRRRLL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover2RRRRRRRLLTree (by decide +kernel)

private def cover2RRRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 61) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-192 / 173) true))
                      (Tree.witness (-192 / 175) true)))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.witness (-192 / 163) true))))
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 31) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) false)))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-50000000 / 38852541) true))))
        (Tree.split
          (Tree.witness (-64 / 55) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-55 / 96) true))
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 48) false)
                (Tree.witness (-192 / 155) true))
              (Tree.witness (-50000000 / 38852541) true)))))
      (Tree.witness (-50000000 / 18699419) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-8 / 7) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-19 / 32) true)))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.witness (-50000000 / 18699419) false)))

private theorem cover2RRRRRRRLRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover2RRRRRRRLRLLTree (by decide +kernel)

private def cover2RRRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 55) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 192) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.witness (-50000000 / 38852541) true))

private theorem cover2RRRRRRRLRLR : Exterior true false true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover2RRRRRRRLRLRTree (by decide +kernel)


private theorem cover2RRRRRRRLRL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRRRRRRLRLL) (hr.symm ▸ cover2RRRRRRRLRLR)

private def cover2RRRRRRRLRRLLTree : Tree :=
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
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-64 / 23) false))))
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 173) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 71) false)
        (Tree.witness (-163 / 192) true))
      (Tree.witness (-3) false)))

private theorem cover2RRRRRRRLRRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover2RRRRRRRLRRLLTree (by decide +kernel)

private def cover2RRRRRRRLRRLRLTree : Tree :=
  (Tree.split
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
                      (Tree.witness (-96 / 89) true)))
                  (Tree.witness (-48 / 41) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-50000000 / 38852541) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.witness (-3 / 4) true))
              (Tree.witness (-192 / 67) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 167) true)
                (Tree.witness (-2 / 3) true))
              (Tree.split
                (Tree.witness (-192 / 157) true)
                (Tree.witness (-127 / 192) true)))
            (Tree.witness (-48 / 41) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 29) true)
                (Tree.witness (-45 / 64) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-48 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 41) true)
              (Tree.witness (-64 / 51) true))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.witness (-67 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-192 / 65) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.witness (-11 / 16) true)))

private theorem cover2RRRRRRRLRRLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover2RRRRRRRLRRLRLTree (by decide +kernel)

private def cover2RRRRRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-155 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-32 / 11) false))
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.witness (-1) true)))
    (Tree.witness (-96 / 31) false))

private theorem cover2RRRRRRRLRRLRR : Exterior true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover2RRRRRRRLRRLRRTree (by decide +kernel)


private theorem cover2RRRRRRRLRRLR : Exterior true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (1 / 4), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRRRRRRLRRLRL) (hr.symm ▸ cover2RRRRRRRLRRLRR)


private theorem cover2RRRRRRRLRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRRRRRRLRRLL) (hr.symm ▸ cover2RRRRRRRLRRLR)

private def cover2RRRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (96 / 23) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 155) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (48 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) false)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-23 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-155 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 11) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (32 / 9) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 47) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-71 / 96) true)))))
            (Tree.witness (192 / 47) false))))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover2RRRRRRRLRRR : Exterior true false true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover2RRRRRRRLRRRTree (by decide +kernel)


private theorem cover2RRRRRRRLRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover2RRRRRRRLRRL) (hr.symm ▸ cover2RRRRRRRLRRR)


private theorem cover2RRRRRRRLR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RRRRRRRLRL) (hr.symm ▸ cover2RRRRRRRLRR)


private theorem cover2RRRRRRRL : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RRRRRRRLL) (hr.symm ▸ cover2RRRRRRRLR)

private def cover2RRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.witness (-3) false)))

private theorem cover2RRRRRRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover2RRRRRRRRTree (by decide +kernel)


private theorem cover2RRRRRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RRRRRRRL) (hr.symm ▸ cover2RRRRRRRR)


private theorem cover2RRRRRR : Exterior true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRRRRRL) (hr.symm ▸ cover2RRRRRRR)

public theorem cover2RRRRRR_checked : Exterior true false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover2RRRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (192 / 41) true))))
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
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
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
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
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-50000000 / 38852541) false)))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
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
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.split
                          (Tree.witness (5 / 32) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (5 / 32) false)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (192 / 41) true)
                              (Tree.witness (15679283 / 100000000) false)))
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
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (5 / 32) false)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true)))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (-192 / 149) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (192 / 41) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (1191 / 2048), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (1191 / 2048), (265 / 1024), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLRTree : Tree :=
  (Tree.split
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
              (Tree.witness (192 / 41) true))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-39 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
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
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (1191 / 2048), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (1191 / 2048), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (1191 / 2048), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (1191 / 2048), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLRTree : Tree :=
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
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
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
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (1055 / 2048), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (1055 / 2048), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (1055 / 2048), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-39 / 64) true))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (-39 / 64) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLRTree : Tree :=
  (Tree.split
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
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (1055 / 2048), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (1055 / 2048), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (1055 / 2048), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (1055 / 2048), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true)))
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
              (Tree.witness (-39 / 64) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-1638027 / 6250000) true))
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
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.split
                              (Tree.witness (-192 / 149) false)
                              (Tree.witness (-1638027 / 6250000) true))))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-1638027 / 6250000) true))))
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-39 / 64) true))
                        (Tree.witness (-39 / 64) true)))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLL
private def cover7RLLLLTree : Tree :=
  (Tree.witness (13 / 64) false)

private theorem cover7RLLLL : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover7RLLLLTree (by decide +kernel)

private def cover7RLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.witness (13 / 48) false))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.witness (-23 / 96) true))
              (Tree.witness (-61 / 64) true))
            (Tree.witness (-1) true))))
      (Tree.witness (43 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.split
                  (Tree.witness (19 / 64) false)
                  (Tree.witness (-181 / 192) true)))
              (Tree.witness (-23 / 24) true))
            (Tree.witness (-31 / 32) true)))
        (Tree.witness (-173 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (11 / 64) false)))
            (Tree.witness (37 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 103) false)
                  (Tree.witness (-15 / 16) true))
                (Tree.split
                  (Tree.witness (16 / 9) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-57 / 64) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (192 / 115) false)))))
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.split
                  (Tree.witness (192 / 107) false)
                  (Tree.witness (-89 / 96) true))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-181 / 192) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-47 / 48) true)))))))

private theorem cover7RLLLRL : Exterior false false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover7RLLLRLTree (by decide +kernel)

private def cover7RLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-43 / 48) true)
      (Tree.split
        (Tree.witness (49 / 192) false)
        (Tree.witness (31 / 192) false)))
    (Tree.split
      (Tree.witness (-179 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.witness (1 / 6) false))
              (Tree.witness (-181 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (-185 / 192) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-187 / 192) true)))))

private theorem cover7RLLLRR : Exterior false false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover7RLLLRRTree (by decide +kernel)


private theorem cover7RLLLR : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7RLLLRL) (hr.symm ▸ cover7RLLLRR)


private theorem cover7RLLL : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLLLL) (hr.symm ▸ cover7RLLLR)

private def cover7RLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 64) false)
        (Tree.split
          (Tree.witness (7 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 31) false)
                (Tree.witness (1 / 6) false))
              (Tree.witness (64 / 23) false))
            (Tree.witness (31 / 192) false))))
      (Tree.witness (11 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (17 / 96) false)))
            (Tree.witness (17 / 96) false))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (41 / 192) false))
              (Tree.witness (-192 / 5) true))
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (-96) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 11) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (96) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (64 / 23) false))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (64 / 3) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (11 / 64) false)))
            (Tree.witness (17 / 96) false))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover7RLLRLL : Exterior false false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover7RLLRLLTree (by decide +kernel)

private def cover7RLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.witness (96 / 29) false))
      (Tree.witness (31 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 17) false))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 53) false)
              (Tree.split
                (Tree.witness (32 / 9) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (35 / 192) false)
                      (Tree.witness (32 / 9) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (192 / 59) false))))
            (Tree.witness (32 / 9) false))
          (Tree.witness (48 / 17) false)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 31) false))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover7RLLRLR : Exterior false false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover7RLLRLRTree (by decide +kernel)


private theorem cover7RLLRL : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7RLLRLL) (hr.symm ▸ cover7RLLRLR)

private def cover7RLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 32) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (8 / 3) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (48 / 19) false))
              (Tree.witness (-47 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (96 / 37) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (96 / 35) false))
              (Tree.witness (17 / 192) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.witness (-15 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7RLLRRLL : Exterior false false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover7RLLRRLLTree (by decide +kernel)

private def cover7RLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.witness (3 / 32) false)))
      (Tree.witness (1 / 12) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 96) true)
        (Tree.witness (-1) true))
      (Tree.witness (-1) true)))

private theorem cover7RLLRRLRLL : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7RLLRRLRLLTree (by decide +kernel)

private def cover7RLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (7 / 96) false)))
            (Tree.witness (48 / 19) false))
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.witness (12 / 5) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.witness (-83 / 96) true)
                    (Tree.witness (7 / 64) false)))
                (Tree.witness (3 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 32) true)
                      (Tree.split
                        (Tree.witness (192 / 77) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-187 / 192) true))
                (Tree.witness (-47 / 48) true)))
            (Tree.witness (16 / 7) false))
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.witness (192 / 79) false)
              (Tree.split
                (Tree.witness (24 / 11) false)
                (Tree.witness (1 / 16) false))))))
      (Tree.split
        (Tree.witness (17 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.witness (192 / 79) false))
          (Tree.witness (13 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-47 / 48) true))
                (Tree.witness (-95 / 96) true))
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-1) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (-1) true))))

private theorem cover7RLLRRLRLR : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover7RLLRRLRLRTree (by decide +kernel)


private theorem cover7RLLRRLRL : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLLRRLRLL) (hr.symm ▸ cover7RLLRRLRLR)

private def cover7RLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.witness (1 / 16) false)))
    (Tree.split
      (Tree.witness (5 / 64) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (1 / 32) false))))

private theorem cover7RLLRRLRR : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover7RLLRRLRRTree (by decide +kernel)


private theorem cover7RLLRRLR : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7RLLRRLRL) (hr.symm ▸ cover7RLLRRLRR)


private theorem cover7RLLRRL : Exterior false false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7RLLRRLL) (hr.symm ▸ cover7RLLRRLR)

private def cover7RLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 3) false)
                (Tree.witness (17 / 192) false))
              (Tree.witness (1 / 12) false))
            (Tree.witness (48 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (-1) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (13 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.witness (-1) true)))
      (Tree.witness (11 / 192) false)))

private theorem cover7RLLRRR : Exterior false false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover7RLLRRRTree (by decide +kernel)


private theorem cover7RLLRR : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7RLLRRL) (hr.symm ▸ cover7RLLRRR)


private theorem cover7RLLR : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLLRL) (hr.symm ▸ cover7RLLRR)


private theorem cover7RLL : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLLL) (hr.symm ▸ cover7RLLR)

public theorem cover7RLL_checked : Exterior false false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover7RLL

end CFM.Six.PhaseCover
