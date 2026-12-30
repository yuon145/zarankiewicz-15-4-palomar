module
public import MaskEncoding
@[expose] public section


namespace Phase72

/-- A minimum of a nonempty set of natural numbers, with no total enumeration. -/
theorem leastNat (Q : Nat → Prop) (e : ∃ n, Q n) :
    ∃ n, Q n ∧ ∀ m, Q m → n ≤ m := by
  obtain ⟨n,h⟩ := e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, Q m ∧ m < n
    · obtain ⟨m,hm,lt⟩ := smaller
      exact ih m lt hm
    · exact ⟨n,h,fun m hm => Nat.le_of_not_gt (fun lt => smaller ⟨m,hm,lt⟩)⟩

/-- For a fixed prefix, a competing word never has a smaller next entry. -/
def LeastWord (Q : List Nat → Prop) (L : List Nat) : Prop :=
  ∀ P x X y Y, L = P ++ x :: X → Q (P ++ y :: Y) → x ≤ y

theorem leastWord (n : Nat) (Q : List Nat → Prop)
    (e : ∃ L, Q L) (len : ∀ L, Q L → L.length = n) :
    ∃ L, Q L ∧ LeastWord Q L := by
  induction n generalizing Q with
  | zero =>
    obtain ⟨L,q⟩ := e
    have h := List.eq_nil_of_length_eq_zero (len L q)
    subst L
    refine ⟨[],q,?_⟩
    intro P x X y Y eq _
    have t := congrArg List.length eq
    simp at t
  | succ n ih =>
    have ex : ∃ x, ∃ T, Q (x :: T) := by
      obtain ⟨L,q⟩ := e
      have h := len L q
      cases L with
      | nil => simp at h
      | cons x t => exact ⟨x,t,q⟩
    obtain ⟨x,head,least⟩ := leastNat (fun x => ∃ T, Q (x::T)) ex
    obtain ⟨T,q,minTail⟩ := ih (fun T => Q (x::T)) head (by
      intro U hu
      exact Nat.succ.inj (len (x::U) hu))
    refine ⟨x::T,q,?_⟩
    intro P a A b B eq test
    cases P with
    | nil =>
      have same : x = a := (List.cons.inj eq).1
      subst a
      exact least b ⟨B,test⟩
    | cons u P =>
      rw [List.cons_append] at eq test
      obtain ⟨rfl,te⟩ := List.cons.inj eq
      exact minTail P a A b B te test

theorem pairwiseByPrefix {α : Type} (R : α → α → Prop) (L : List α)
    (h : ∀ P x T, L = P ++ x :: T → ∀ y ∈ T, R x y) : L.Pairwise R := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    exact List.pairwise_cons.mpr ⟨h [] x L rfl,
      ih fun P a T eq => h (x::P) a T (by rw [List.cons_append,eq])⟩

theorem splitTwo {α : Type} (C : List α) (k : Nat) (hk : k+1 < C.length) :
    ∃ L a b R, C = L ++ a :: b :: R ∧ L.length = k := by
  have h : k < C.length := by omega
  have e := List.take_append_drop k C
  rw [List.drop_eq_getElem_cons h,List.drop_eq_getElem_cons hk] at e
  exact ⟨C.take k,_,_,_,e.symm,List.length_take_of_le (by omega)⟩

end Phase72
