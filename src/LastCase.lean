module
public import Linked9
public import Phase9High
@[expose] public section

namespace Nine
open Z15 Deletion

theorem last_case (h14 : Bound 14 129) (small : ¬ ∃ M, Small M) :
    Bound 15 145 ↔ ¬ ∃ M, Regular M 12 13 :=
  (split_two h14 small).trans
    ⟨fun a => a.1,fun a => ⟨a,High.exclude_fourteen⟩⟩

/-- Direct statement about an exact counterexample, without dependencies
on the 14x14 bound or the small case, but retaining the minimum hypothesis. -/
theorem force_12_13 (M : Fin 15 → Fin 15 → Bool) (safe : ¬ HasRect M)
    (count : rawWeight M = 146) (low : MinNine M) :
    ¬ Cap M 11 ∧ Cap M 13 := by
  have core : Core M := ⟨(noFour_iff_rect M).mpr safe,count⟩
  exact ⟨fun cap => safe (band_rect M low cap (Nat.le_of_eq count.symm)),High.cap13 M core low⟩
end Nine
#check @Nine.last_case
#check @Nine.force_12_13
#print axioms Nine.last_case
#print axioms Nine.force_12_13
