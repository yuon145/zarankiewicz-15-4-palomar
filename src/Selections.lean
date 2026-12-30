module
public import Common
@[expose] public section

/- A second, size-independent reading of the statement. Select by injections,
and count the true entries in a flattened array. No use of numerical bounds. -/
namespace Zarankiewicz15
open Deletion
variable {n : Nat}

def box (M : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin 4 → Fin n, Function.Injective r ∧ Function.Injective c ∧
    ∀ i j : Fin 4, M (r i) (c j) = true

def total (M : Fin n → Fin n → Bool) : Nat :=
  ((List.finRange n).flatMap fun r => (List.finRange n).map (M r)).count true

private theorem pick (L : List (Fin n)) (hd : L.Nodup) (h : L.length = 4) :
    ∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ i, f i ∈ L := by
  let f := fun i : Fin 4 => L[i.val]'(by omega)
  refine ⟨f, ?_, fun i => List.getElem_mem _⟩
  have d := List.pairwise_iff_getElem.mp hd
  intro a b e
  have h₁ : ¬ a.val < b.val := fun lt => (d a.val b.val (by omega) (by omega) lt) e
  have h₂ : ¬ b.val < a.val := fun lt => (d b.val a.val (by omega) (by omega) lt) e.symm
  exact Fin.ext (by omega)

private theorem distinct (f : Fin 4 → Fin n) (hf : Function.Injective f) :
    (List.ofFn f).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt
  rw [List.getElem_ofFn, List.getElem_ofFn]
  intro e
  have : i = j := congrArg Fin.val (hf e)
  omega

theorem box_iff (M : Fin n → Fin n → Bool) : HasRect M ↔ box M := by
  constructor
  · rintro ⟨a,b,ad,bd,al,bl,m⟩
    obtain ⟨r,hr,x⟩ := pick a ad al
    obtain ⟨c,hc,y⟩ := pick b bd bl
    exact ⟨r,c,hr,hc,fun i j => m _ (x i) _ (y j)⟩
  · rintro ⟨r,c,hr,hc,m⟩
    refine ⟨List.ofFn r,List.ofFn c,distinct r hr,distinct c hc,
      List.length_ofFn,List.length_ofFn,?_⟩
    intro x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact m i j

private theorem row_total (f : Fin n → Bool) (L : List (Fin n)) :
    (L.map f).count true = (L.map fun j => if f j then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,List.count_cons,List.sum_cons,ih]
    cases f x <;> simp [Nat.add_comm]

theorem total_eq (M : Fin n → Fin n → Bool) : total M = rawWeight M := by
  unfold total rawWeight
  rw [List.count_flatMap]
  exact congrArg List.sum (List.map_congr_left fun r _ => row_total (M r) _)

theorem by_selections (k : Nat) :
    Bound n k ↔ ∀ M : Fin n → Fin n → Bool, ¬ box M → total M ≤ k := by
  unfold Bound
  simp only [box_iff,total_eq]
end Zarankiewicz15
#print axioms Zarankiewicz15.by_selections
