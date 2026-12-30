module
public import MinOrder
public import Budget
public import Tie
public import FixOrder
@[expose] public section


/-! Choose a lexicographically minimum word of row keys over all orderings
of the residual rows and the pivot's support. An adjacent swap that leaves
the earlier column histories unchanged cannot improve its first changed row.
Only after fixing those orders do we sort the exterior columns. -/
namespace Phase72
open Z15 Deletion Z15Review71

def innerMask (M : Mat) (C : List I) (x : I) := pack (fun j => !(M x j)) C
def outerMask (M : Mat) (R : List I) (j : I) := pack (fun i => M i j) R
def keyAt (M : Mat) (C : List I) (x : I) := rowKey (innerMask M C x)

def Words (M : Mat) (A B : List I) (W : List Nat) : Prop :=
  ∃ R C : List I, R.Perm A ∧ C.Perm B ∧ W = R.map (keyAt M C)

theorem rows_sorted (M : Mat) (A B R C : List I)
    (hr : R.Perm A) (hc : C.Perm B)
    (smallest : LeastWord (Words M A B) (R.map (keyAt M C))) :
    RowSorted (R.map (innerMask M C)) := by
  apply List.pairwise_map.mpr
  apply pairwiseByPrefix
  intro P x T h y hy
  obtain ⟨S,E,rfl⟩ := List.append_of_mem hy
  subst R
  have swap : (P ++ y :: x :: (S ++ E)).Perm (P ++ x :: (S ++ y :: E)) := by
    apply List.Perm.append_left
    exact (List.Perm.swap x y _).trans (List.Perm.cons x List.perm_middle.symm)
  change keyAt M C x ≤ keyAt M C y
  apply smallest (P.map (keyAt M C)) _ ((S ++ y :: E).map (keyAt M C)) _
    ((x :: (S ++ E)).map (keyAt M C))
  · rw [List.map_append,List.map_cons]
  · exact ⟨_,C,swap.trans hr,hc,by simp only [List.map_append,List.map_cons]⟩

theorem rows_tied (M : Mat) (A B R C : List I)
    (hr : R.Perm A) (hc : C.Perm B) (len : C.length = 8)
    (smallest : LeastWord (Words M A B) (R.map (keyAt M C))) :
    Tied (R.map (innerMask M C)) := by
  intro P m S eq
  obtain ⟨F,Q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨x,G,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp hq
  subst P
  apply (tieOK_iff _ _).mpr
  intro k hk hist low
  obtain ⟨L,a,b,T,rfl,lk⟩ := splitTwo C k (by omega)
  subst k
  let C' := L ++ b :: a :: T
  have alt : C'.Perm B := ((List.Perm.swap a b T).append_left L).trans hc
  have unchanged : F.map (keyAt M C') = F.map (keyAt M (L ++ a :: b :: T)) := by
    apply List.map_congr_left
    intro i hi
    have e := hist _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have bits := pack_bits (fun j => !(M i j)) L T a b
    unfold innerMask at e
    rw [bits.1,bits.2] at e
    exact congrArg rowKey (pack_eq_swap _ _ _ _ _ e)
  have le : keyAt M (L ++ a :: b :: T) x ≤ keyAt M C' x := by
    apply smallest (F.map (keyAt M (L ++ a :: b :: T))) _ (G.map (keyAt M (L ++ a :: b :: T))) _
      (G.map (keyAt M C'))
    · rw [List.map_append,List.map_cons]
    · exact ⟨_,C',hr,alt,by rw [List.map_append,List.map_cons,unchanged]⟩
  have bits := pack_bits (fun j => !(M x j)) L T a b
  unfold innerMask at low ⊢
  rw [bits.1] at low
  rw [bits.2]
  cases high : !(M x b) with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr le (key_lt_swap _ _ _ _ _ len low high))

theorem inner_orders (M : Mat) (A B : List I) (len : B.length = 8) :
    ∃ R C : List I, R.Perm A ∧ C.Perm B ∧ RowSorted (R.map (innerMask M C)) ∧
      Tied (R.map (innerMask M C)) := by
  have existsW : ∃ W, Words M A B W := ⟨_,A,B,.refl _,.refl _,rfl⟩
  have lengths : ∀ W, Words M A B W → W.length = A.length := by
    rintro W ⟨R,C,hr,_,rfl⟩
    rw [List.length_map,hr.length_eq]
  obtain ⟨W,⟨R,C,hr,hc,rfl⟩,best⟩ := leastWord _ _ existsW lengths
  exact ⟨R,C,hr,hc,rows_sorted M A B R C hr hc best,
    rows_tied M A B R C hr hc (hc.length_eq.trans len) best⟩

theorem outer_order (M : Mat) (R B : List I) :
    ∃ D : List I, D.Perm B ∧ ColSorted (D.map (outerMask M R)) := by
  let le := fun i j => decide (colKey (outerMask M R i) ≤ colKey (outerMask M R j))
  refine ⟨B.mergeSort le,List.mergeSort_perm B le, List.pairwise_map.mpr ?_⟩
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have tot : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  exact (List.pairwise_mergeSort tr tot B).imp (fun h => of_decide_eq_true h)

def Z (M : Mat) := (allLines.erase 0).map (zeros M 0)
def O (M : Mat) := (outside M 0).map (ones M 0)

def Ordered (M : Mat) : Prop :=
  row M allLines 0 = 8 ∧ RowSorted (Z M) ∧ Tied (Z M) ∧ ColSorted (O M)

/-- Every solution and *each choice* of degree-eight pivot have at least
one representative. This does not claim uniqueness of representatives. -/
theorem canonical (M : Mat) (a : I) (ha : row M allLines a = 8) :
    ∃ r c : I → I, (allLines.map r).Perm allLines ∧ (allLines.map c).Perm allLines ∧
      r 0 = a ∧ Ordered (rename M r c) := by
  obtain ⟨R,C,hr,hc,sorted,tied⟩ := inner_orders M (allLines.erase a) (inside M a)
    (inside_size M a ha)
  obtain ⟨D,hd,cs⟩ := outer_order M R (outside M a)
  obtain ⟨r,c,rp,cp,r0,er,ec,ed⟩ := realize_orders M a R C D hr hc hd
  refine ⟨r,c,rp,cp,r0,?_⟩
  unfold Ordered Z O
  rw [rename_row M r c cp,r0,zeros_vector M r c R C er ec,ones_vector M r c R D er ed]
  exact ⟨ha,sorted,tied,cs⟩

theorem ordered_iff : (∃ M, Small M) ↔ ∃ N, Small N ∧ Ordered N := by
  constructor
  · rintro ⟨M,sm⟩
    obtain ⟨a,ha⟩ := sm.2.2.2
    obtain ⟨r,c,hr,hc,_,ord⟩ := canonical M a ha
    exact ⟨_,rename_small M r c hr hc sm,ord⟩
  · rintro ⟨M,sm,_⟩
    exact ⟨M,sm⟩

end Phase72
