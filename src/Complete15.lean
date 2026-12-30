module
public import Linked10
public import JobsDone
public import Witness
@[expose] public section


namespace Zarankiewicz15
open Z15 Deletion

theorem upper_from_order14 (h14 : Bound 14 129) : Bound 15 145 := by
  have d : ∀ M, NoFour M → DeletedBound129 M :=
    fun M safe => deleted_of_14 h14 M ((noFour_iff_rect M).mp safe)
  exact Middle.upper_of_earlier h14 (Review75.exclude_small_given d)

/-- The lower witness is the public construction of pinetail-a. -/
theorem lower : ∃ M : Fin 15 → Fin 15 → Bool, ¬ HasRect M ∧ rawWeight M = 145 :=
  ⟨Witness.W, (noFour_iff_rect _).mp Witness.valid.1, Witness.valid.2⟩
end Zarankiewicz15
#print axioms Zarankiewicz15.upper_from_order14
#print axioms Zarankiewicz15.lower
