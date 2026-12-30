module
public import Final9
public import Phase10
@[expose] public section


namespace Middle
open Deletion Z15

theorem pending : Pending := residual.mp Ten.exclude_middle

theorem upper_of_earlier (h14 : Bound 14 129) (small : ¬ ∃ M, Small M) :
    Bound 15 145 :=
  (last_dense h14 small).mpr pending

theorem regular_upper (M : Fin 15 → Fin 15 → Bool)
    (safe : ¬ HasRect M) (hw : rawWeight M = 146) (low : MinNine M) : False := by
  obtain ⟨top,cap⟩ := Nine.force_12_13 M safe hw low
  exact safe (Ten.impossible M low top cap hw)
end Middle
#check @Middle.pending
#check @Middle.upper_of_earlier
#print axioms Middle.pending
#print axioms Middle.regular_upper
#print axioms Middle.upper_of_earlier
