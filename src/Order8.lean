module
public import Basic8
@[expose] public section


/-!
Masks are ordered by increasing deficit count and decreasing mask value.
When the shorter input is exhausted there was no strict improvement at
any position examined, so `smaller` returns false.
-/
namespace EightB

def rowKey (m : Nat) := pc m * 1024 + (1023 - m)
def smaller : List Nat → List Nat → Bool
  | x::X, y::Y =>
      if rowKey x = rowKey y then smaller X Y else decide (rowKey x < rowKey y)
  | _, _ => false

def Sorted (W : List Nat) : Prop := W.Pairwise fun a b => rowKey a ≤ rowKey b

def Optimal (W : List Nat) : Prop :=
  ∀ U Q : List Nat, U.Perm W → Q.Perm (List.range 10) →
    smaller (U.map (remask Q)) W = false

theorem smaller_append {A B : List Nat} (X Y : List Nat)
    (h : smaller A B = true) : smaller (A ++ X) (B ++ Y) = true := by
  induction A generalizing B with
  | nil => simp [smaller] at h
  | cons x A ih =>
    cases B with
    | nil => simp [smaller] at h
    | cons y B =>
      by_cases e : rowKey x = rowKey y
      · simp only [smaller, e, ↓reduceIte, List.cons_append] at h ⊢
        exact ih h
      · simpa only [smaller,e,↓reduceIte,List.cons_append] using h

theorem Optimal.sub {W U V Q : List Nat} (h : Optimal W) (su : U.Sublist W)
    (pv : V.Perm U) (pq : Q.Perm (List.range 10)) :
    smaller (V.map (remask Q)) W = false := by
  obtain ⟨T,pt⟩ := su.exists_perm_append
  have r := h _ _ ((pv.append_right T).trans pt.symm) pq
  rw [List.map_append] at r
  apply Bool.eq_false_iff.mpr
  intro bad
  have hit := smaller_append (T.map (remask Q)) [] bad
  rw [List.append_nil, r] at hit
  contradiction

theorem Optimal.prefix {P T : List Nat} (h : Optimal (P++T)) : Optimal P := by
  intro V Q pv pq
  have r := h _ _ (pv.append_right T) pq
  rw [List.map_append] at r
  apply Bool.eq_false_iff.mpr
  intro bad
  exact Bool.noConfusion (r.symm.trans (smaller_append _ _ bad))

theorem Optimal.initial {W P T Q V : List Nat} (h : Optimal W) (eq : W = P++T)
    (pv : V.Perm P) (pq : Q.Perm (List.range 10)) :
    smaller (V.map (remask Q)) P = false := by
  subst W
  exact h.prefix V Q pv pq

theorem rowKey_mono {x y : Nat} (h : rowKey x ≤ rowKey y) : pc x ≤ pc y := by
  unfold rowKey at h
  omega
end EightB
