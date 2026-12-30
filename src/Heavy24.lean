module
public import Glue24
@[expose] public section


/-! Tail lists are generated non-strictly by row key. Nothing is removed
because a mask occurred earlier. Only upper bounds on excesses and
individual compatibility with the pair prefix are used. -/
namespace Phase75
open Phase72 Phase73 Review72 Phase72.DM Z15Review71

def compatible24 (P : List Nat) (m : Nat) :=
  P.Pairwise (fun a b => 5 ≤ pc 8 (a ||| b ||| m))
instance (P : List Nat) (m : Nat) : Decidable (compatible24 P m) := by
  unfold compatible24; infer_instance

theorem compatible_prefix (P : List Nat) (m : Nat)
    (h : ∀ a b : Nat, [a,b].Sublist P → 5 ≤ pc 8 (a ||| b ||| m)) : compatible24 P m := by
  unfold compatible24
  induction P with
  | nil => exact .nil
  | cons x xs ih =>
    exact List.pairwise_cons.mpr ⟨fun b hb => h x b ((List.singleton_sublist.mpr hb).cons_cons x),
      ih (fun a b hab => h a b (hab.cons x))⟩

def ready24 (t u l : Nat) (m : Nat) : Bool :=
  decide (l ≤ rowKey m ∧ pc 8 m ≤ t+3 ∧ up24 m ≤ u)

def passes24 (K : Keys) (t : Nat) (Z : List Nat) :=
  if t ≤ 2 then (holes t).all fun v => decide (Z ∈ K (key24 Z + v)) else true

def examine24 (K : Keys) : Nat → Nat → Nat → List Nat → List Nat → Bool
  | 0,t,_,Z,_ => passes24 K t Z
  | n+1,t,u,Z,Q =>
    passes24 K t Z && Q.all fun m =>
      examine24 K n (t+3-pc 8 m) (u-up24 m) (Z++[m])
        (Q.filter (ready24 (t+3-pc 8 m) (u-up24 m) (rowKey m)))

def Prepared (t u : Nat) (S Q : List Nat) :=
  S ⊆ Q ∧ RowSorted S ∧ (∀ m ∈ S, 4 ≤ pc 8 m) ∧
    cost 8 S ≤ t + 3*S.length ∧ sm S up24 ≤ u

theorem ready_tail (m t u : Nat) (S Q : List Nat) (h : Prepared t u (m::S) Q) :
    Prepared (t+3-pc 8 m) (u-up24 m) S
      (Q.filter (ready24 (t+3-pc 8 m) (u-up24 m) (rowKey m))) := by
  obtain ⟨sub,ord,w,c,g⟩ := h
  rw [cost_cons,List.length_cons] at c
  rw [sm_cons] at g
  have tail := fun x (hx : x ∈ S) => w x (List.mem_cons_of_mem m hx)
  refine ⟨?_,rowSorted_tail ord,tail,by omega,by omega⟩
  intro x hx
  refine List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem m hx),?_⟩
  apply decide_eq_true
  have low := (cost_lower 8 3 S (fun a ha => Nat.le_trans (by decide : 3 ≤ 4) (tail a ha))).2 x hx
  have f : up24 x ≤ sm S up24 := by
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    rw [sm_append,sm_cons]; omega
  exact ⟨(List.pairwise_cons.mp ord).1 x hx,by omega,by omega⟩

theorem examine_sound (K : Keys) (k n t u : Nat) (A S Q : List Nat)
    (chk : examine24 K n t u A Q = true) (len : S.length ≤ n)
    (ct : cost 8 A + t = k + 3*A.length) (budget : t ≤ k)
    (small : k + 3*(A++S).length ≤ 2 + cost 8 (A++S))
    (ready : Prepared t u S Q) : Covers K (k+2) (A++S) := by
  induction n generalizing t u A S Q with
  | _ =>
    cases S with
    | nil =>
      rw [List.append_nil] at small ⊢
      have ok : passes24 K t A = true := by
        first | exact chk
              | rw [examine24,Bool.and_eq_true] at chk;exact chk.1
      rw [passes24,ite_eq_left (by omega),List.all_eq_true] at ok
      intro v hv
      have wa : 3*A.length ≤ cost 8 A := by
        -- Supplied as a structural invariant via the remaining budget.
        omega
      rw [show k+2-2-(cost 8 A-3*A.length) = t by omega] at hv
      exact of_decide_eq_true (ok _ hv)
    | cons m S =>
      first | (rw [List.length_cons] at len; omega)
            | skip
      all_goals
        rename_i n ih
        rw [examine24,Bool.and_eq_true,List.all_eq_true] at chk
        have hx := chk.2 m (ready.1 List.mem_cons_self)
        have lo := (cost_lower 8 3 _ (fun a ha => Nat.le_trans (by decide : 3 ≤ 4) (ready.2.2.1 a ha))).2 m List.mem_cons_self
        have cap := ready.2.2.2.1
        rw [List.length_cons] at lo cap len
        have eq : (A++[m])++S = A++m::S := by simp
        rw [← eq] at small ⊢
        apply ih _ _ _ _ _ hx (by omega) _ (by have := ready.2.2.1 m List.mem_cons_self; omega) small (ready_tail m t u _ _ ready)
        rw [cost_append,List.length_append,cost_cons]
        change cost 8 A + (pc 8 m + 0) + _ = k + 3*(A.length+1)
        omega
end Phase75
