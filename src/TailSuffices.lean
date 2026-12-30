module
public import MasksTail
@[expose] public section


/-!
Sufficient hypotheses for the numerical mask test. The list of proposed
exterior columns may have repeated values. Positions, not values, are
selected in each four-fold intersection. No converse is required.
-/
namespace TailSuffices
open MasksTail

def quads : List Nat → List Nat
  | [] => []
  | x :: xs => ((triples xs).map fun y => x &&& y) ++ quads xs

theorem ok_and (x y : Nat) (hy : y < 16384) (hok : ok y = true) :
    ok (x &&& y) = true := by
  have small := (ClearBits.three y hy).mp (beq_iff_eq.mp hok)
  have xy : x &&& y < 16384 := Nat.lt_of_le_of_lt Nat.and_le_right hy
  apply beq_iff_eq.mpr
  apply (ClearBits.three (x &&& y) xy).mpr
  apply Nat.le_trans _ small
  unfold ClearBits.pop
  have e : (List.range 14).filter (fun j => (x &&& y).testBit j) =
      ((List.range 14).filter y.testBit).filter x.testBit := by
    rw [List.filter_filter]
    exact List.filter_congr (fun i _ => Nat.testBit_and x y i)
  rw [e]
  exact List.length_filter_le _ _

theorem accepts_three (D : List Nat)
    (h : ∀ t ∈ triples (columns D), ok (mandatory D &&& t) = true) :
    accepts 3 D = true :=
  List.all_eq_true.mpr h

theorem pool_mem {x : Nat} {C : List Nat}
    (w : x < 16384 ∧ ClearBits.pop x = 10) (h : tests (triples C) x = true) :
    x ∈ pool C := by
  apply List.mem_filter.mpr
  refine ⟨(ChooseMasks.masks14 _).mpr w, List.all_eq_true.mpr ?_⟩
  intro t ht
  exact List.all_eq_true.mp h t (List.mem_filter.mp ht).1

def Good (C : List Nat) : Prop := ∀ z ∈ quads C, ok z = true

theorem good_cons {x : Nat} {C : List Nat} (h : Good (x :: C)) :
    tests (triples C) x = true ∧ Good C := by
  unfold Good at h
  rw [quads] at h
  constructor
  · apply List.all_eq_true.mpr
    intro y hy
    exact h _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y,hy,rfl⟩)))
  · exact fun z hz => h z (List.mem_append.mpr (Or.inr hz))

theorem test_step {x y : Nat} {P T : List Nat}
    (h : tests ((P.map fun z => y &&& z) ++ T) x = true) :
    tests P (x &&& y) = true ∧ tests T x = true := by
  have b := List.all_eq_true.mp h
  refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro z hz
    change ok (x &&& y &&& z) = true
    rw [Nat.and_assoc]
    exact b _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨z,hz,rfl⟩)))
  · exact fun z hz => b z (List.mem_append.mpr (Or.inr hz))

theorem triples_cons {x y : Nat} {C : List Nat}
    (h : tests (triples (y :: C)) x = true) :
    tests (pairs C) (x &&& y) = true ∧ tests (triples C) x = true := by
  rw [triples] at h
  exact test_step h

theorem pairs_cons {x y : Nat} {C : List Nat}
    (h : tests (pairs (y :: C)) x = true) :
    tests C (x &&& y) = true ∧ tests (pairs C) x = true := by
  rw [pairs] at h
  exact test_step h

theorem accepts_small (D : List Nat) (k : Nat) (hk : k ≤ 2) (X : List Nat)
    (hlen : X.length = 1 + k) (weights : ∀ x ∈ X, x < 16384 ∧ ClearBits.pop x = 10)
    (safe : ∀ z ∈ quads (X ++ columns D), ok z = true) : accepts k D = true := by
  obtain ⟨x,X,rfl⟩ := List.exists_cons_of_ne_nil (l := X) (by intro he; simp [he] at hlen; omega)
  have wx := weights x (by simp)
  have valid : Good (x :: (X ++ columns D)) := safe
  obtain ⟨xt,vs⟩ := good_cons valid
  cases X with
  | nil =>
    have e : k = 0 := by simp at hlen; omega
    subst k
    have mem : x ∈ pool (columns D) := pool_mem wx xt
    change (! (pool (columns D)).isEmpty) = true
    exact (Bool.not_eq_true' _).mpr (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem))
  | cons y X =>
    have wy := weights y (by simp)
    obtain ⟨xy,xt'⟩ := triples_cons (y := y) (C := X ++ columns D) xt
    obtain ⟨yt,vs'⟩ := good_cons (x := y) (C := X ++ columns D) vs
    cases X with
    | nil =>
      have e : k = 1 := by simp at hlen; omega
      subst k
      have mx : x ∈ pool (columns D) := pool_mem wx xt'
      have my : y ∈ pool (columns D) := pool_mem wy yt
      simp only [accepts,Nat.reduceBEq,Bool.true_or,Bool.and_true,↓reduceIte,
        Bool.false_eq_true,List.any_eq_true]
      exact ⟨x,mx,y,my,xy⟩
    | cons z X =>
      have e : k = 2 ∧ X = [] := by
        simp only [List.length_cons] at hlen
        exact ⟨by omega,List.length_eq_zero_iff.mp (by omega)⟩
      obtain ⟨rfl,rfl⟩ := e
      have wz := weights z (by simp)
      obtain ⟨zt,_⟩ := good_cons (x := z) (C := columns D) vs'
      obtain ⟨xyz,xy'⟩ := pairs_cons (y := z) (C := columns D) xy
      obtain ⟨xz,xt''⟩ := triples_cons (y := z) (C := columns D) xt'
      obtain ⟨yz,yt'⟩ := triples_cons (y := z) (C := columns D) yt
      have mx := pool_mem wx xt''
      have my := pool_mem wy yt'
      have mz := pool_mem wz zt
      simp only [accepts,Nat.reduceBEq,Bool.false_or,↓reduceIte,Bool.false_eq_true,
        List.any_eq_true,Bool.and_eq_true,more]
      exact ⟨x,mx,y,my,xy',z,mz,⟨xz,yz⟩,xyz⟩

end TailSuffices
#print axioms TailSuffices.ok_and
#print axioms TailSuffices.accepts_three
#print axioms TailSuffices.accepts_small
