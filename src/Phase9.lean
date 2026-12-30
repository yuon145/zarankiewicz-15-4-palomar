module
public import NineAll
public import NineReduction
public import NineProved
public import NineTrim
@[expose] public section


namespace Nine
open Deletion Z15
/-- The projected list was inferred from every valid minimal representative. -/
theorem coverage : AllInside := Walks.coverage
theorem tail_complete : TailComplete := proved_terminal

theorem rule11 {M : Mat} (h : Regular M 11 11) : Rule M :=
  neighbor_rule coverage tail_complete h

/-- The Phase 9 result. Neither the order-14 bound nor any other branch is assumed. -/
theorem exclude_eleven : ¬ ∃ M, Regular M 11 11 := close coverage tail_complete

theorem eleven_upper (M : Mat) (safe : NoFour M) (low : MinNine M)
    (cap : Cap M 11) (top : ¬ Cap M 10) : weight M ≤ 145 := by
  apply Nat.le_of_not_gt
  intro more
  exact exclude_eleven (trim11 M safe low cap top more)

theorem eleven_rect (M : Fin 15 → Fin 15 → Bool)
    (low : MinNine M) (cap : Cap M 11) (top : ¬ Cap M 10)
    (big : 146 ≤ rawWeight M) : HasRect M := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_le_of_gt big (eleven_upper M ((noFour_iff_rect M).mpr no) low cap top)

def Remaining2 : Prop := (¬ ∃ M, Regular M 12 13) ∧ (¬ ∃ M, Regular M 14 15)

theorem reduce_three {U : Prop}
    (three : U ↔ (¬ ∃ M, Regular M 11 11) ∧ Remaining2) : U ↔ Remaining2 :=
  three.trans ⟨fun h => h.2,fun h => ⟨exclude_eleven,h⟩⟩
end Nine
#check @Nine.exclude_eleven
#check @Nine.eleven_rect
#print axioms Nine.coverage
#print axioms Nine.tail_complete
#print axioms Nine.exclude_eleven
#print axioms Nine.eleven_rect
#print axioms Nine.reduce_three
