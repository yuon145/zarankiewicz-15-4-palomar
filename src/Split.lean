module
public import Structure
@[expose] public section


/-! The five remaining obligations are statements about matrices.
No C++ computation, satisfiability result or numerical count is used here. -/
namespace Deletion

open Z15

def Core (M : Mat) := NoFour M ∧ weight M = 146
def MinNine (M : Mat) : Prop := (∀ i, 9 ≤ row M allLines i) ∧ ColumnMin9 M
def Cap (M : Mat) (d : Nat) : Prop :=
  (∀ i, row M allLines i ≤ d) ∧ (∀ j, col M allLines j ≤ d)

def Small (M : Mat) : Prop := Core M ∧ ColumnMin9 M ∧
  (∀ x, 8 ≤ row M allLines x) ∧ ∃ i, row M allLines i = 8

def Regular (M : Mat) (lo hi : Nat) : Prop :=
  Core M ∧ MinNine M ∧ ¬Cap M (lo - 1) ∧ Cap M hi

/-- No disjointness assumption or completeness claim about any *implementation*. -/
def Exclusions : Prop :=
  (¬ ∃ M, Small M) ∧
  (¬ ∃ M, Regular M 10 10) ∧
  (¬ ∃ M, Regular M 11 11) ∧
  (¬ ∃ M, Regular M 12 13) ∧
  (¬ ∃ M, Regular M 14 15)

theorem cap15 (M : Mat) : Cap M 15 := by
  have h : ∀ f : I → Nat, (∀ i, f i ≤ 1) → total allLines f ≤ 15 := by
    intro f hf
    have hc := upper (s := allLines) (f := f) (g := fun _ => 1) (fun i _ => hf i)
    rw [tot_const, Nat.mul_one] at hc
    rw [show allLines.length = 15 from List.length_finRange] at hc
    exact hc
  constructor
  · intro i
    exact h (bit M i) (fun j => by unfold bit; split <;> decide)
  · intro j
    exact h (fun i => bit M i j) (fun i => by unfold bit; split <;> decide)

theorem exceeds9 (M : Mat) (hw : weight M = 146) : ¬Cap M 9 := by
  intro cap
  have h := upper (s := allLines) (f := row M allLines) (g := fun _ => 9)
    (fun i _ => cap.1 i)
  rw [tot_const, show allLines.length = 15 from List.length_finRange] at h
  unfold weight at hw
  omega

theorem split_iff (h14 : Bound 14 129) : Bound 15 145 ↔ Exclusions := by
  rw [list_upper_iff]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> rintro ⟨M,e⟩ <;> exact h ⟨M,e.1⟩
  · rintro ⟨s,d10,d11,d12,d14⟩ ⟨M,hm,hw⟩
    obtain ⟨N,_,safe,count,_,hr,hc⟩ := normalize h14 M hm hw
    have core : Core N := ⟨safe,count⟩
    by_cases e : ∃ i, row N allLines i = 8
    · exact s ⟨N,core,hc,hr,e⟩
    have mn : MinNine N := by
      refine ⟨?_,hc⟩
      intro i
      have ne : row N allLines i ≠ 8 := fun hi => e ⟨i,hi⟩
      have := hr i
      omega
    by_cases c10 : Cap N 10
    · exact d10 ⟨N,core,mn,exceeds9 N count,c10⟩
    by_cases c11 : Cap N 11
    · exact d11 ⟨N,core,mn,c10,c11⟩
    by_cases c13 : Cap N 13
    · exact d12 ⟨N,core,mn,c11,c13⟩
    exact d14 ⟨N,core,mn,c13,cap15 N⟩

end Deletion
