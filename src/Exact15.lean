module
public import Selections
public import Max44
public import Complete15
public import Public14
@[expose] public section

namespace Zarankiewicz15
open Deletion

theorem upper : Bound 15 145 := upper_from_order14 Ten.order14

theorem exact145 :
    (∃ M : Fin 15 → Fin 15 → Bool, ¬ HasRect M ∧ rawWeight M = 145) ∧
    (∀ M : Fin 15 → Fin 15 → Bool, ¬ HasRect M → rawWeight M ≤ 145) :=
  ⟨lower, upper⟩

theorem z15_4_4 : z44 15 = 145 := value_of_bounds lower upper

theorem rectangle (M : Fin 15 → Fin 15 → Bool) (size : 146 ≤ rawWeight M) :
    ∃ R C : List (Fin 15), R.Nodup ∧ C.Nodup ∧ R.length = 4 ∧ C.length = 4 ∧
      ∀ r ∈ R, ∀ c ∈ C, M r c = true := by
  apply Classical.byContradiction
  intro safe
  exact (Nat.not_lt_of_ge (upper M safe)) size

theorem by_injections :
    (∃ M : Fin 15 → Fin 15 → Bool, ¬ box M ∧ total M = 145) ∧
    (∀ M : Fin 15 → Fin 15 → Bool, ¬ box M → total M ≤ 145) := by
  refine ⟨?_, (by_selections 145).mp upper⟩
  obtain ⟨M,h,w⟩ := lower
  exact ⟨M,fun a => h ((box_iff M).mpr a),(total_eq M).trans w⟩
end Zarankiewicz15
#print Deletion.HasRect
#print Deletion.rawWeight
#check @Zarankiewicz15.exact145
#check @Zarankiewicz15.rectangle
#print axioms Zarankiewicz15.upper
#print axioms Zarankiewicz15.exact145
#print axioms Zarankiewicz15.rectangle
#check @Zarankiewicz15.z15_4_4
#print axioms Zarankiewicz15.z15_4_4
#check @Zarankiewicz15.by_injections
#print axioms Zarankiewicz15.by_injections
