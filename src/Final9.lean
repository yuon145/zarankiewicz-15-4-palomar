module
public import LastCase
public import Middle9
@[expose] public section

namespace Middle
open Z15 Deletion Nine

/-- This is an exact search obligation. It still concerns FULL matrices.
The 101 threshold restricts the selected pivot and columns. -/
def Pending : Prop := ¬ ∃ M, Regular M 12 13 ∧ Dense M

theorem residual : (¬ ∃ M, Regular M 12 13) ↔ Pending := by
  constructor
  · exact fun no ⟨M,h,_⟩ => no ⟨M,h⟩
  · rintro no ⟨M,h⟩
    rcases dense h with d|d
    · exact no ⟨M,h,d⟩
    · exact no ⟨transpose M,flip h,d⟩

theorem last_dense (h14 : Bound 14 129) (small : ¬ ∃ M, Small M) :
    Bound 15 145 ↔ Pending := (Nine.last_case h14 small).trans residual

theorem exact_counterexample {M : Mat} (safe : ¬ HasRect M) (size : rawWeight M = 146)
    (low : MinNine M) :
    ∃ N, (N = M ∨ N = transpose M) ∧ Regular N 12 13 ∧ Dense N ∧ Eleven N := by
  obtain ⟨big,cap⟩ := force_12_13 M safe size low
  have h : Regular M 12 13 := ⟨⟨(noFour_iff_rect M).mpr safe,size⟩,low,big,cap⟩
  rcases dense h with d|d
  · exact ⟨M,.inl rfl,h,d,drop_one d⟩
  · exact ⟨transpose M,.inr rfl,flip h,d,drop_one d⟩
end Middle
#check @Middle.last_dense
#check @Middle.exact_counterexample
#print axioms Middle.last_dense
#print axioms Middle.exact_counterexample
