module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (3) true)
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 173) false)
            (Tree.split
              (Tree.witness (32 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (57 / 64) false)
                  (Tree.witness (-187 / 192) true))
                (Tree.witness (16 / 15) false))))
          (Tree.split
            (Tree.witness (192 / 61) true)
            (Tree.split
              (Tree.witness (96 / 29) true)
              (Tree.witness (11 / 12) false)))))
      (Tree.witness (192 / 163) false)))

private theorem cover2LRLLLRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2LRLLLRRLTree (by decide +kernel)

private def cover2LRLLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.witness (32 / 9) true))
          (Tree.witness (24 / 7) true))
        (Tree.witness (192 / 59) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 151) false)
            (Tree.split
              (Tree.witness (24 / 7) true)
              (Tree.witness (-53 / 64) true)))
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.witness (32 / 9) true)
              (Tree.witness (-43 / 48) true))))
        (Tree.witness (192 / 151) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.witness (-79 / 96) true))
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.witness (192 / 139) false))
                (Tree.witness (-163 / 192) true))))
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.witness (192 / 59) true)
              (Tree.witness (-169 / 192) true)))))
      (Tree.split
        (Tree.witness (-43 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-169 / 192) true))
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-85 / 96) true)))
          (Tree.witness (-55 / 64) true)))))

private theorem cover2LRLLLRRRLLLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLLLRRRLLLLTree (by decide +kernel)

private def cover2LRLLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 55) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1) false)
              (Tree.split
                (Tree.witness (192 / 55) true)
                (Tree.witness (-41 / 48) true)))
            (Tree.witness (192 / 59) true))
          (Tree.witness (96 / 29) true))
        (Tree.witness (192 / 59) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.split
              (Tree.witness (192 / 59) true)
              (Tree.witness (-173 / 192) true)))
          (Tree.witness (-85 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 59) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.split
                    (Tree.witness (192 / 139) false)
                    (Tree.witness (-79 / 96) true)))
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 47) false)
                    (Tree.witness (-7 / 8) true)))))
            (Tree.split
              (Tree.witness (96 / 29) true)
              (Tree.split
                (Tree.witness (35 / 64) false)
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4 / 3) false)
                      (Tree.split
                        (Tree.witness (16 / 5) true)
                        (Tree.witness (-83 / 96) true)))
                    (Tree.witness (-27 / 32) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 19) true)
              (Tree.witness (-167 / 192) true))
            (Tree.split
              (Tree.witness (24 / 7) true)
              (Tree.witness (-163 / 192) true)))))
      (Tree.split
        (Tree.witness (-43 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.witness (96 / 31) true))
                (Tree.witness (192 / 155) false))
              (Tree.witness (-169 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 5) true)
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.witness (64 / 21) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.split
                    (Tree.witness (32 / 25) false)
                    (Tree.witness (-173 / 192) true)))
                (Tree.witness (-175 / 192) true))))
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.witness (192 / 61) true)
              (Tree.witness (-89 / 96) true)))))))

private theorem cover2LRLLLRRRLLLR : Exterior true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLLLRRRLLLRTree (by decide +kernel)


private theorem cover2LRLLLRRRLLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLRRRLLLL) (hr.symm ▸ cover2LRLLLRRRLLLR)

private def cover2LRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 29) true)
        (Tree.split
          (Tree.witness (-57 / 64) true)
          (Tree.witness (64 / 21) true)))
      (Tree.witness (-167 / 192) true))
    (Tree.split
      (Tree.witness (192 / 59) true)
      (Tree.witness (-27 / 32) true)))

private theorem cover2LRLLLRRRLLR : Exterior true false true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2LRLLLRRRLLRTree (by decide +kernel)


private theorem cover2LRLLLRRRLL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRRRLLL) (hr.symm ▸ cover2LRLLLRRRLLR)

private def cover2LRLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (64 / 21) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.witness (192 / 139) false))
                  (Tree.split
                    (Tree.witness (-161 / 192) true)
                    (Tree.witness (64 / 47) false))))))
          (Tree.witness (48 / 35) false))
        (Tree.witness (96 / 77) false)))
    (Tree.split
      (Tree.witness (32 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 61) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (3) true)
                    (Tree.witness (4 / 3) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 145) false)
                      (Tree.witness (-167 / 192) true))
                    (Tree.witness (4 / 3) false))))
              (Tree.witness (3) true)))
          (Tree.witness (4 / 3) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (96 / 73) false))
                  (Tree.split
                    (Tree.witness (-175 / 192) true)
                    (Tree.witness (48 / 37) false))))
              (Tree.split
                (Tree.witness (64 / 21) true)
                (Tree.split
                  (Tree.witness (192 / 65) true)
                  (Tree.split
                    (Tree.witness (-43 / 48) true)
                    (Tree.witness (192 / 67) true))))))
          (Tree.witness (64 / 49) false)))))

private theorem cover2LRLLLRRRLRL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2LRLLLRRRLRLTree (by decide +kernel)

private def cover2LRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 17) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-139 / 192) true)
          (Tree.witness (-45 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (192 / 155) false))
                (Tree.witness (-167 / 192) true))
              (Tree.split
                (Tree.witness (192 / 65) true)
                (Tree.witness (-7 / 8) true)))
            (Tree.witness (-167 / 192) true))
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.witness (-149 / 192) true)))))
    (Tree.split
      (Tree.witness (3) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 65) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 65) true)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (96 / 35) true))
            (Tree.witness (-137 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 21) true)
                (Tree.witness (-55 / 64) true))
              (Tree.witness (192 / 65) true))
            (Tree.witness (-5 / 6) true))
          (Tree.witness (8 / 3) true)))))

private theorem cover2LRLLLRRRLRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2LRLLLRRRLRRTree (by decide +kernel)


private theorem cover2LRLLLRRRLR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRRRLRL) (hr.symm ▸ cover2LRLLLRRRLRR)


private theorem cover2LRLLLRRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRRRLL) (hr.symm ▸ cover2LRLLLRRRLR)

private def cover2LRLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 27) false)
              (Tree.witness (-169 / 192) true))
            (Tree.witness (6 / 5) false))
          (Tree.witness (89 / 96) false))
        (Tree.witness (-96 / 55) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (83 / 96) false)
              (Tree.split
                (Tree.witness (-57 / 64) true)
                (Tree.split
                  (Tree.witness (5 / 6) false)
                  (Tree.witness (-181 / 192) true))))
            (Tree.witness (64 / 55) false))
          (Tree.witness (155 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 163) false)
                  (Tree.witness (-61 / 64) true))
                (Tree.split
                  (Tree.witness (96 / 83) false)
                  (Tree.witness (-61 / 64) true)))
              (Tree.witness (-89 / 96) true)))
          (Tree.split
            (Tree.witness (-191 / 192) true)
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.witness (-95 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-179 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 53) false)
                  (Tree.witness (-29 / 32) true))
                (Tree.split
                  (Tree.witness (192 / 61) true)
                  (Tree.witness (-59 / 64) true)))
              (Tree.witness (-59 / 64) true)))
          (Tree.split
            (Tree.witness (-31 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 103) false)
                (Tree.split
                  (Tree.witness (57 / 64) false)
                  (Tree.witness (-187 / 192) true)))
              (Tree.witness (-187 / 192) true))))
        (Tree.witness (-61 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 96) true)
            (Tree.witness (192 / 65) true))
          (Tree.split
            (Tree.witness (-191 / 192) true)
            (Tree.split
              (Tree.witness (85 / 96) false)
              (Tree.witness (-1) true))))
        (Tree.witness (-187 / 192) true))))

private theorem cover2LRLLLRRRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2LRLLLRRRRLTree (by decide +kernel)

private def cover2LRLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 79) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 151) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.witness (-32 / 19) false))
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.witness (-16 / 9) false))))
          (Tree.witness (192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 169) false)
            (Tree.witness (-24 / 13) false))
          (Tree.witness (31 / 32) false))))
    (Tree.split
      (Tree.witness (23 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 79) false)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (192 / 151) false))
                  (Tree.witness (-96 / 53) false)))
              (Tree.split
                (Tree.witness (64 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (192 / 155) false))
                  (Tree.split
                    (Tree.witness (-63 / 64) true)
                    (Tree.witness (1) false))))))
          (Tree.witness (1) false))
        (Tree.witness (64 / 61) false))))

private theorem cover2LRLLLRRRRRL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2LRLLLRRRRRLTree (by decide +kernel)

private def cover2LRLLLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 155) false)
          (Tree.witness (192 / 71) true))
        (Tree.witness (8 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.witness (63 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 169) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (192 / 161) false))
                (Tree.witness (-192 / 101) false)))
            (Tree.split
              (Tree.witness (31 / 32) false)
              (Tree.split
                (Tree.witness (192 / 71) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (15 / 16) false))))))
        (Tree.witness (187 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 17) true)
                (Tree.witness (-32 / 17) false))
              (Tree.witness (-179 / 192) true)))
          (Tree.witness (-11 / 12) true))
        (Tree.split
          (Tree.witness (16 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 13) false)
              (Tree.witness (-55 / 64) true))
            (Tree.split
              (Tree.witness (192 / 73) true)
              (Tree.witness (-83 / 96) true)))))
      (Tree.split
        (Tree.witness (-192 / 103) false)
        (Tree.split
          (Tree.witness (96 / 85) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 43) false)
              (Tree.witness (-32 / 17) false))
            (Tree.split
              (Tree.witness (1) false)
              (Tree.witness (-192 / 97) false)))))))

private theorem cover2LRLLLRRRRRRL : Exterior true false true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover2LRLLLRRRRRRLTree (by decide +kernel)

private def cover2LRLLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 17) true)
      (Tree.witness (64 / 61) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 35) true)
              (Tree.witness (-181 / 192) true))
            (Tree.split
              (Tree.witness (192 / 67) true)
              (Tree.witness (-15 / 16) true)))
          (Tree.witness (-15 / 16) true))
        (Tree.split
          (Tree.witness (192 / 161) false)
          (Tree.witness (64 / 25) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 181) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (47 / 48) false)
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (47 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (95 / 96) false))
                (Tree.witness (-2) false)))
            (Tree.split
              (Tree.witness (185 / 192) false)
              (Tree.split
                (Tree.witness (64 / 25) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (179 / 192) false)))))))))

private theorem cover2LRLLLRRRRRRR : Exterior true false true (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover2LRLLLRRRRRRRTree (by decide +kernel)


private theorem cover2LRLLLRRRRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLRRRRRRL) (hr.symm ▸ cover2LRLLLRRRRRRR)


private theorem cover2LRLLLRRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRRRRRL) (hr.symm ▸ cover2LRLLLRRRRRR)


private theorem cover2LRLLLRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRRRRL) (hr.symm ▸ cover2LRLLLRRRRR)


private theorem cover2LRLLLRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRRRL) (hr.symm ▸ cover2LRLLLRRRR)


private theorem cover2LRLLLRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLRRL) (hr.symm ▸ cover2LRLLLRRR)

public theorem cover2LRLLLRR_checked : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2LRLLLRR
private def cover5LLRRRRRLRLRLRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-23 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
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
                              (Tree.witness (-25 / 96) true))
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-47 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-25 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (25000000 / 5300587) true))
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 43) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRLRLRLRRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (1 / 8) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRRRR)


private theorem cover5LLRRRRRLRLRLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRRR)

public theorem cover5LLRRRRRLRLRLRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-8 / 3) true))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))))
      (Tree.split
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
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (289 / 512), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (289 / 512), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (289 / 512), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (-8 / 3) true))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true)))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))))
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
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRLTree : Tree :=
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
                (Tree.witness (-8 / 3) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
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
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-8 / 3) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 18699419) true)))))
                (Tree.witness (-8 / 3) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-8 / 3) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-29 / 48) true)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-8 / 3) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLRTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-8 / 3) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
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
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLLTree : Tree :=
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-8 / 3) true))))
    (Tree.split
      (Tree.split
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
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false))))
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
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-8 / 3) true)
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
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-8 / 3) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
                      (Tree.witness (15679283 / 100000000) false)))))))))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-8 / 3) true)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRLTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRLTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (-8 / 3) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRLTree : Tree :=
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
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (579 / 1024), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (579 / 1024), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (255 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (255 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-8 / 3) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (255 / 1024), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (255 / 1024), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 4 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (255 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 4 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (255 / 1024), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (579 / 1024), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (579 / 1024), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (289 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (289 / 512), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRL_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRL
private def cover5RLRRRLRRRRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-13 / 24) true))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-13 / 32) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-29 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (17 / 192) false))
                (Tree.witness (96 / 23) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-13 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 23) true)
                        (Tree.split
                          (Tree.witness (-2 / 3) true)
                          (Tree.witness (-67 / 192) true)))
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-127 / 192) true))
                  (Tree.split
                    (Tree.witness (3 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.witness (192 / 47) true))))))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (64 / 39) false))
              (Tree.witness (1 / 12) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (13 / 192) false)))))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (96 / 59) false)
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.witness (192 / 47) true)))))

private theorem cover5RLRRRLRRRRLRLLLLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLRLLLLLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-37 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-125 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.witness (-7 / 12) true)))))

private theorem cover5RLRRRLRRRRLRLLLLLR : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLRLLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLLLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRRLRLLLLLL) (hr.symm ▸ cover5RLRRRLRRRRLRLLLLLR)

private def cover5RLRRRLRRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (4) true))))

private theorem cover5RLRRRLRRRRLRLLLLR : Exterior false true false (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover5RLRRRLRRRRLRLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRRLRLLLLL) (hr.symm ▸ cover5RLRRRLRRRRLRLLLLR)

private def cover5RLRRRLRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-17 / 32) true))
            (Tree.witness (11 / 192) false)))
        (Tree.split
          (Tree.witness (1 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (1 / 16) false)
                    (Tree.witness (-83 / 192) true))))
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (48 / 29) false)))))
            (Tree.witness (5 / 96) false))))
      (Tree.witness (-9 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (96 / 59) false)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5RLRRRLRRRRLRLLLR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLRLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLRLLLL) (hr.symm ▸ cover5RLRRRLRRRRLRLLLR)

private def cover5RLRRRLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-41 / 96) true)
      (Tree.witness (4) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 119) false)
        (Tree.witness (-53 / 96) true))
      (Tree.witness (64 / 41) false)))

private theorem cover5RLRRRLRRRRLRLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) 0 cover5RLRRRLRRRRLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLRLLL) (hr.symm ▸ cover5RLRRRLRRRRLRLLR)

private def cover5RLRRRLRRRRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.witness (8 / 5) false))
              (Tree.witness (3 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.split
                      (Tree.witness (19 / 192) false)
                      (Tree.witness (-67 / 96) true)))
                  (Tree.witness (1 / 12) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (96 / 23) true))
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (19 / 192) false)
                      (Tree.split
                        (Tree.witness (4) true)
                        (Tree.witness (17 / 192) false))))))
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (5 / 48) false)
                      (Tree.split
                        (Tree.witness (4) true)
                        (Tree.witness (3 / 32) false))))
                  (Tree.witness (1 / 12) false)))))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (4) true)))))
        (Tree.witness (1 / 12) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (19 / 192) false))
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.witness (-73 / 192) true))))
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (8 / 5) false)
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (192 / 119) false)))))))
    (Tree.split
      (Tree.witness (19 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (7 / 96) false))
                (Tree.witness (-1 / 3) true)))))
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.witness (192 / 121) false))
              (Tree.witness (7 / 96) false)))))))

private theorem cover5RLRRRLRRRRLRLRLLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLRLRLLLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (-3 / 8) true)))
                  (Tree.witness (-11 / 16) true)))
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.witness (-133 / 192) true))))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (-23 / 64) true))
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.witness (-67 / 192) true)))
                  (Tree.witness (-131 / 192) true)))
              (Tree.witness (17 / 192) false))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-3 / 8) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-17 / 24) true)))))
      (Tree.witness (-133 / 192) true))
    (Tree.witness (-11 / 16) true))

private theorem cover5RLRRRLRRRRLRLRLLLRLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 cover5RLRRRLRRRRLRLRLLLRLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-45 / 64) true)))
            (Tree.witness (-3 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-89 / 192) true))
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.witness (-25 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.witness (-19 / 48) true)))
        (Tree.split
          (Tree.witness (-37 / 96) true)
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (-27 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.witness (-45 / 64) true)
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-17 / 24) true)))))
        (Tree.witness (-133 / 192) true))))

private theorem cover5RLRRRLRRRRLRLRLLLRLR : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover5RLRRRLRRRRLRLRLLLRLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLRLLLRL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLLRLL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLLRLR)

private def cover5RLRRRLRRRRLRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-137 / 192) true)))
          (Tree.witness (17 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-47 / 64) true))
              (Tree.witness (-47 / 64) true)))
          (Tree.witness (1 / 12) false))
        (Tree.witness (-47 / 64) true)))
    (Tree.witness (13 / 192) false))

private theorem cover5RLRRRLRRRRLRLRLLLRRL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 cover5RLRRRLRRRRLRLRLLLRRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (-137 / 192) true))))
        (Tree.witness (-77 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.witness (1 / 12) false))
        (Tree.witness (-37 / 96) true))))

private theorem cover5RLRRRLRRRRLRLRLLLRRRLL : Exterior false true false (⟨(0), (1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 cover5RLRRRLRRRRLRLRLLLRRRLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRLRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-35 / 96) true))))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (1 / 12) false)))
            (Tree.witness (-45 / 64) true)))
        (Tree.witness (64 / 41) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-17 / 48) true))
                (Tree.witness (17 / 192) false)))
            (Tree.witness (192 / 49) true))
          (Tree.witness (5 / 64) false))
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.witness (96 / 25) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-3 / 8) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-35 / 96) true)))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-23 / 32) true))
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.witness (-23 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-17 / 48) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-67 / 192) true)))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-139 / 192) true))
          (Tree.witness (-139 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.witness (48 / 13) true))
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 17) true)
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (-35 / 96) true)))
              (Tree.witness (-139 / 192) true)))))))

private theorem cover5RLRRRLRRRRLRLRLLLRRRLR : Exterior false true false (⟨(0), (1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 cover5RLRRRLRRRRLRLRLLLRRRLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLRLLLRRRL : Exterior false true false (⟨(0), (1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLLRRRLL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLLRRRLR)

private def cover5RLRRRLRRRRLRLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.witness (-3 / 8) true))
        (Tree.witness (7 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.witness (-37 / 96) true))
        (Tree.witness (5 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (96 / 25) true))
            (Tree.witness (13 / 192) false)))
        (Tree.witness (7 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-139 / 192) true)))
        (Tree.split
          (Tree.witness (-3 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (-47 / 64) true))
            (Tree.witness (-35 / 48) true))))))

private theorem cover5RLRRRLRRRRLRLRLLLRRRR : Exterior false true false (⟨(1 / 16), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(1 / 16), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLRLRLLLRRRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLRLLLRRR : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(1 / 16), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLLRRRL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLLRRRR)


private theorem cover5RLRRRLRRRRLRLRLLLRR : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLLRRL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLLRRR)


private theorem cover5RLRRRLRRRRLRLRLLLR : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLLRL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLLRR)


private theorem cover5RLRRRLRRRRLRLRLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLLL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLLR)

private def cover5RLRRRLRRRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-35 / 48) true))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.witness (4) true)
          (Tree.witness (-145 / 192) true))
        (Tree.witness (192 / 49) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-45 / 64) true)))
      (Tree.split
        (Tree.witness (-3 / 4) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.witness (96 / 25) true))))
            (Tree.witness (96 / 23) true))
          (Tree.witness (-23 / 32) true)))))

private theorem cover5RLRRRLRRRRLRLRLLR : Exterior false true false (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5RLRRRLRRRRLRLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLRLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRRLRLRLLL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLLR)

private def cover5RLRRRLRRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (1 / 16) false)))
              (Tree.witness (-67 / 96) true))
            (Tree.witness (3 / 64) false)))
        (Tree.witness (11 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.witness (-23 / 32) true)))
        (Tree.witness (13 / 192) false))
      (Tree.witness (-143 / 192) true)))

private theorem cover5RLRRRLRRRRLRLRLR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLRLRLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLRLRLL) (hr.symm ▸ cover5RLRRRLRRRRLRLRLR)

private def cover5RLRRRLRRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-73 / 192) true)
                      (Tree.split
                        (Tree.witness (-25 / 64) true)
                        (Tree.split
                          (Tree.witness (-35 / 96) true)
                          (Tree.witness (-47 / 64) true))))
                    (Tree.witness (-5 / 12) true))))))
          (Tree.witness (-83 / 192) true))))
    (Tree.witness (3 / 2) false))

private theorem cover5RLRRRLRRRRLRLRRL : Exterior false true false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 1 cover5RLRRRLRRRRLRLRRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.witness (1 / 16) false))
          (Tree.witness (-25 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (64 / 41) false))
            (Tree.witness (5 / 96) false))
          (Tree.witness (64 / 41) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 48) true)
                      (Tree.witness (5 / 96) false))
                    (Tree.witness (-85 / 192) true)))
                (Tree.witness (-77 / 192) true)))
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (5 / 96) false)))
          (Tree.witness (-89 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 16) false)
                    (Tree.witness (-77 / 192) true))
                  (Tree.witness (1 / 16) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 192) false)
                    (Tree.witness (-41 / 96) true))
                  (Tree.split
                    (Tree.witness (5 / 96) false)
                    (Tree.witness (-25 / 64) true)))))
            (Tree.witness (3 / 64) false))
          (Tree.witness (-73 / 192) true))))
    (Tree.split
      (Tree.witness (192 / 121) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (192 / 121) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-71 / 96) true))
            (Tree.witness (-139 / 192) true))
          (Tree.witness (192 / 125) false)))))

private theorem cover5RLRRRLRRRRLRLRRR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 1 cover5RLRRRLRRRRLRLRRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRLRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLRLRRL) (hr.symm ▸ cover5RLRRRLRRRRLRLRRR)


private theorem cover5RLRRRLRRRRLRLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLRLRL) (hr.symm ▸ cover5RLRRRLRRRRLRLRR)


private theorem cover5RLRRRLRRRRLRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRRRRLRLL) (hr.symm ▸ cover5RLRRRLRRRRLRLR)

private def cover5RLRRRLRRRRLRRLTree : Tree :=
  (Tree.witness (-7 / 12) true)

private theorem cover5RLRRRLRRRRLRRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 cover5RLRRRLRRRRLRRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-139 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-37 / 96) true)
                          (Tree.witness (-45 / 64) true))
                        (Tree.witness (-45 / 64) true))
                      (Tree.witness (-5 / 12) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-35 / 96) true)
                          (Tree.witness (-133 / 192) true))
                        (Tree.split
                          (Tree.witness (-11 / 32) true)
                          (Tree.witness (-35 / 48) true)))
                      (Tree.witness (-25 / 64) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-85 / 192) true))
                    (Tree.split
                      (Tree.witness (-137 / 192) true)
                      (Tree.witness (-19 / 48) true))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-77 / 192) true)
                          (Tree.witness (-137 / 192) true))
                        (Tree.witness (-137 / 192) true)))
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-3 / 8) true)
                          (Tree.witness (-137 / 192) true))
                        (Tree.witness (-137 / 192) true))))
                  (Tree.witness (-139 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-19 / 48) true))
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.split
                        (Tree.witness (-73 / 192) true)
                        (Tree.witness (-133 / 192) true))))
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-47 / 64) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-139 / 192) true))
    (Tree.witness (-137 / 192) true))

private theorem cover5RLRRRLRRRRLRRRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 cover5RLRRRLRRRRLRRRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 64) true)
                        (Tree.witness (-139 / 192) true))
                      (Tree.witness (-7 / 16) true)))
                  (Tree.witness (-21 / 32) true))))
            (Tree.witness (-91 / 192) true)))
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-17 / 32) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 53) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-27 / 64) true))))
                (Tree.witness (192 / 49) true))
              (Tree.witness (-45 / 64) true))
            (Tree.split
              (Tree.witness (32 / 9) true)
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (48 / 13) true)))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.witness (-13 / 32) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (5 / 96) false))
            (Tree.witness (-7 / 16) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5RLRRRLRRRRLRRRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5RLRRRLRRRRLRRRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLRRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLRRRL) (hr.symm ▸ cover5RLRRRLRRRRLRRRR)


private theorem cover5RLRRRLRRRRLRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRRRRLRRL) (hr.symm ▸ cover5RLRRRLRRRRLRRR)


private theorem cover5RLRRRLRRRRLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRRLRL) (hr.symm ▸ cover5RLRRRLRRRRLRR)

public theorem cover5RLRRRLRRRRLR_checked : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5RLRRRLRRRRLR

end CFM.Six.PhaseCover
