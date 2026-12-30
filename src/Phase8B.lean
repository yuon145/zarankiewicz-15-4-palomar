module
public import Close8B
public import MapFinal8
public import AllRoots8
public import Done8
@[expose] public section


namespace EightB
open Z15 Deletion

theorem complete_roots : ∀ P ∈ tops, ∃ D, start8 P D ∧ Complete P D (17 - 2*P.length) :=
  all_roots (end_valid mapFinalists)

/-- Every array satisfying the original inner conditions has a listed presentation. -/
theorem coverage : CloseTail.Coverage :=
  coverage_of_roots complete_roots

/-- No counterexample with all degrees in {9,10}. No coverage parameter. -/
theorem exclude_ten : ¬ ∃ M, Deletion.Regular M 10 10 :=
  CloseTail.exclude_ten_of_coverage coverage

theorem large_line (M : Fin 15 → Fin 15 → Bool)
    (safe : ¬ HasRect M) (size : rawWeight M = 146) (low : MinNine M) :
    (∃ i, 11 ≤ row M allLines i) ∨ (∃ j, 11 ≤ col M allLines j) := by
  apply Classical.byContradiction
  intro h
  have hi : Cap M 10 := by
    constructor
    · intro i
      have : ¬ 11 ≤ row M allLines i := fun a => h (.inl ⟨i,a⟩)
      omega
    · intro j
      have : ¬ 11 ≤ col M allLines j := fun a => h (.inr ⟨j,a⟩)
      omega
  exact exclude_ten ⟨M,⟨(noFour_iff_rect M).mpr safe,size⟩,low,exceeds9 M size,hi⟩

def Remaining3 : Prop :=
  (¬ ∃ M, Regular M 11 11) ∧
  (¬ ∃ M, Regular M 12 13) ∧
  (¬ ∃ M, Regular M 14 15)

/-- A plug-in for the four-way equivalence in Review75. The original proof
of that equivalence is external to the standalone Phase 8B package. -/
theorem reduce_four {U : Prop}
    (four : U ↔ (¬ ∃ M, Regular M 10 10) ∧ Remaining3) :
    U ↔ Remaining3 :=
  four.trans ⟨fun h => h.2, fun h => ⟨exclude_ten,h⟩⟩

theorem split_three (h14 : Bound 14 129) (small : ¬ ∃ M, Small M) :
    Bound 15 145 ↔ Remaining3 :=
  reduce_four ((split_iff h14).trans ⟨fun h => h.2, fun r => ⟨small,r⟩⟩)

end EightB
#check @EightB.coverage
#check @EightB.exclude_ten
#check @EightB.large_line
#check @EightB.split_three
#print axioms EightB.coverage
#print axioms EightB.exclude_ten
#print axioms EightB.large_line
#print axioms EightB.split_three
