module
public import Outside
public import TenReduction
@[expose] public section


/-!
A finite obstruction for Regular 10 10. No original "safe" assumption
occurs in the target of the reduction. The last step still needs a
certified finite search. E is a list of column indices, not row masks.
-/
namespace TenFrontier
open Z15 Deletion TenPivot TenMark TenOutside TenReduction

def mustHit (M : Mat) (a i : I) : Bool :=
  (row M (L M a) i == 2) ||
  ((row M (L M a) i == 0) && decide (row M (inside M a) i ≤ 5))

def LowTest (M : Mat) (a : I) : Prop :=
  (L M a).length = 3 ∧ (U M a).length = 4 ∧
  (∀ j ∈ inside M a, (j ∈ L M a → col M (U M a) j ≤ 1) ∧
    (j ∉ L M a → col M (U M a) j = 3)) ∧
  ∀ x ∈ inside M a, ∀ y ∈ inside M a, ∀ z ∈ inside M a,
    x ≠ y → x ≠ z → y ≠ z →
    ((rest a).filter (fun i => M i x && M i y && M i z && mustHit M a i)).length ≤ 3

def HighTest (M : Mat) (a : I) (k : Nat) : Prop :=
  ∃ X : List I, X.length = 1 + k ∧ X.Nodup ∧
    (∀ j ∈ X, j ∉ inside M a ∧ (support M a j).length = 10) ∧
    (X.map (support M a)).Nodup ∧
    ∀ x ∈ inside M a ++ X, ∀ y ∈ inside M a ++ X,
    ∀ z ∈ inside M a ++ X, ∀ j ∈ inside M a ++ X,
    x ≠ y → x ≠ z → x ≠ j → y ≠ z → y ≠ j → z ≠ j →
    ((rest a).filter (fun i => M i x && M i y && M i z && M i j)).length ≤ 3

/-- These are the conditions the new C++ search tests, up to row/column order. -/
def Candidate (M : Mat) (a : I) (k : Nat) : Prop :=
  (inside M a).length = 10 ∧ (rest a).length = 14 ∧
  TenLocal.Local M (rest a) (inside M a) ∧
  (∀ x ∈ rest a, row M (inside M a) x ≤ 7) ∧
  4 ≤ ((rest a).filter fun i => row M (inside M a) i == 7).length ∧
  k ≤ 3 ∧ total (rest a) (row M (inside M a)) + k = 90 ∧
  (k = 3 → LowTest M a) ∧ (k < 3 → HighTest M a k)

theorem low_test {M : Mat} (safe : NoFour M) {a : I} (sig : Signature M a) :
    LowTest M a := by
  obtain ⟨len,lu,cols,j,nj,_,needed⟩ := sig
  refine ⟨len,lu,cols,?_⟩
  intro x hx y hy z hz xy xz yz
  have xj : x ≠ j := fun e => nj (e ▸ hx)
  have yj : y ≠ j := fun e => nj (e ▸ hy)
  have zj : z ≠ j := fun e => nj (e ▸ hz)
  apply Nat.le_trans _ (four_rest safe a x y z j xy xz xj yz yj zj)
  apply filter_le
  intro i hi
  obtain ⟨old,hit⟩ := (Bool.and_eq_true _ _).mp hi
  have e : Mandatory M a i := by
    simpa only [mustHit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,Mandatory] using hit
  exact (Bool.and_eq_true _ _).mpr ⟨old,needed i e⟩

theorem high_test {M : Mat} (h : Regular M 10 10) (a : I)
    (ha : row M allLines a = 10) : HighTest M a (row M (TenCount.lowCols M) a) := by
  have nd : (E M a).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  refine ⟨E M a,E_len h a ha,nd,fun j hj => ⟨outside a j hj,support_len a j hj⟩,
    supports_nodup h a,?_⟩
  intro x _ y _ z _ j _
  exact four_rest h.1.1 a x y z j

theorem to_candidate {M : Mat} (h : Regular M 10 10) :
    ∃ N a k, Candidate N a k := by
  obtain ⟨N,_,hn,a,g,p,s⟩ := normalize_ten h
  obtain ⟨lc,lr,loc,hi,m,_,w⟩ := p
  refine ⟨N,a,row N (TenCount.lowCols N) a,lc,lr,loc,hi,w,g.2.1,m,?_,
    fun _ => high_test hn a g.1⟩
  intro eq
  apply low_test hn.1.1
  apply s
  omega

/-- Explicitly conditional. The finite obligation is NOT an axiom. -/
theorem exclude_ten_of_no_candidate
    (finite : ¬ ∃ N a k, Candidate N a k) : ¬ ∃ M, Regular M 10 10 := by
  rintro ⟨M,h⟩
  exact finite (to_candidate h)

end TenFrontier
#print axioms TenFrontier.low_test
#print axioms TenFrontier.high_test
#print axioms TenFrontier.to_candidate
#print axioms TenFrontier.exclude_ten_of_no_candidate
