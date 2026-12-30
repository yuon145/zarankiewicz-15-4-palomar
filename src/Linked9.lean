module
public import Phase9
public import Band8
@[expose] public section

namespace Nine
open Deletion Z15
theorem band_upper (M : Mat) (safe : NoFour M) (low : MinNine M)
    (cap : Cap M 11) : weight M ≤ 145 := by
  by_cases c : Cap M 10
  · exact EightB.band_upper M safe low c
  · exact eleven_upper M safe low cap c

theorem band_rect (M : Fin 15 → Fin 15 → Bool)
    (low : MinNine M) (cap : Cap M 11)
    (big : 146 ≤ rawWeight M) : HasRect M := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_le_of_gt big (band_upper M ((noFour_iff_rect M).mpr no) low cap)

theorem split_two (h14 : Bound 14 129) (small : ¬ ∃ M, Small M) :
    Bound 15 145 ↔ Remaining2 := reduce_three (EightB.split_three h14 small)
end Nine
#check @Nine.band_rect
#check @Nine.split_two
#print axioms Nine.band_upper
#print axioms Nine.band_rect
#print axioms Nine.split_two
