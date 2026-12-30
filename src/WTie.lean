module
public import WValid
public import NineCanon
@[expose] public section


/-!
If consecutive columns agree in every row of an optimal prefix, its
next row cannot put a zero at the smaller position alone. Swapping
these columns would preserve the prefix and increase its next mask.
-/
namespace Nine.Wide
open MasksTail

theorem digit_context (X Y Z : List Bool) (lt : addDigits X < addDigits Y) :
    addDigits (Z ++ X) < addDigits (Z ++ Y) := by
  induction Z with
  | nil => exact lt
  | cons z Z ih => rw [List.cons_append,List.cons_append,addDigits,addDigits]; omega

theorem range_pair (j : Nat) (hj : j+1 < 11) :
    ∃ K, List.range 11 = List.range j ++ j::(j+1)::K := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show j+2 ≤ 11 by omega)
  refine ⟨(List.range k).map (fun i => j+2+i),?_⟩
  rw [e,List.range_add,List.range_succ,List.range_succ]
  simp

theorem improve_same_prefix (Q P : List Nat) (x : Nat)
    (keep : ∀ m ∈ P, remask Q m = m) (lt : x < remask Q x) :
    improve9 Q (P ++ [x]) (P ++ [x]) = true := by
  induction P with
  | nil => simp [improve9,Ne.symm (Nat.ne_of_lt lt),lt]
  | cons m P ih =>
    rw [List.cons_append,improve9]
    simp only [keep m List.mem_cons_self,↓reduceIte]
    exact ih (fun t ht => keep t (List.mem_cons_of_mem _ ht))

theorem tied {P T : List Nat} {x : Nat} (opt : Optimal (P ++ x::T))
    (v : Valid (P ++ x::T)) (j : Nat) (hj : j+1 < 11)
    (e : ∀ m ∈ P, m.testBit j = m.testBit (j+1)) (s : x.testBit j = true) :
    x.testBit (j+1) = true := by
  cases t : x.testBit (j+1) with
  | true => rfl
  | false =>
    obtain ⟨K,c⟩ := range_pair j hj
    let Q := List.range j ++ (j+1)::j::K
    have perm : Q.Perm (List.range 11) := by
      rw [c]
      exact (List.Perm.swap j (j+1) K).append_left (List.range j)
    have bound (m) (hm : m ∈ P ++ [x]) : m < 2048 := by
      apply v.bd
      simp only [List.mem_append,List.mem_singleton] at hm
      rcases hm with h|rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self
    have keep (m : Nat) (hm : m ∈ P) : remask Q m = m := by
      have id := remask_id m (bound _ (List.mem_append_left _ hm))
      rw [c] at id
      simp only [Q,remask,List.map_append,List.map_cons,e m hm] at id ⊢
      exact id
    have lt : x < remask Q x := by
      have id := remask_id x (bound _ (List.mem_append_right _ List.mem_cons_self))
      rw [c] at id
      apply Nat.lt_of_le_of_lt (Nat.le_of_eq id.symm)
      simp only [Q,remask,List.map_append,List.map_cons,s,t]
      apply digit_context
      simp only [addDigits, Bool.false_eq_true,↓reduceIte]
      omega
    have pref : Optimal (P ++ [x]) := by
      apply Optimal.prefix (T := T)
      simpa using opt
    have imp := improve_same_prefix Q P x keep lt
    apply False.elim
    exact shrink9_no (V := P ++ [x]) (Q := Q) pref bound (by
      simp only [shrink9,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨List.Perm.refl _,perm⟩,imp⟩)

end Nine.Wide
#print axioms Nine.Wide.tied
