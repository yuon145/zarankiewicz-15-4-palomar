module
public import HeavyPivot
public import NoWide
@[expose] public section


namespace Ten
open Z15 Deletion Nine
/-- Neither a 14×14 bound nor an exclusion of the sparse case is
needed for this degree interval. -/
theorem exclude_middle : ¬ ∃ M, Regular M 12 13 :=
  PairTen.close (fun _ h => no_heavy h)

theorem impossible (M : Fin 15 → Fin 15 → Bool) (low : MinNine M)
    (top : ¬ Cap M 11) (cap : Cap M 13)
    (size : rawWeight M = 146) : HasRect M := by
  apply Classical.byContradiction
  intro safe
  exact exclude_middle ⟨M,⟨(noFour_iff_rect M).mpr safe,size⟩,low,top,cap⟩
end Ten
#check @Ten.exclude_middle
#print axioms Ten.exclude_middle
#print axioms Ten.impossible
