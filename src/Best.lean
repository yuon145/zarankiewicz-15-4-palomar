module
public import Canonical
@[expose] public section


/-! Retain the exact least word witness when passing to an ordered matrix.
    The original matrix and its index lists need not be recovered from the renamed one. -/
namespace Review72
open Phase72 Z15 Deletion Z15Review71

def Optimal (zs : List Nat) : Prop :=
  ∃ (M : Mat) (A B R C : List I), R.Perm A ∧ C.Perm B ∧ C.length = 8 ∧
    LeastWord (Words M A B) (R.map (keyAt M C)) ∧ R.map (innerMask M C) = zs

theorem choose_optimal (h : ∃ M, Small M) :
    ∃ N, Small N ∧ Ordered N ∧ Optimal (Z N) := by
  obtain ⟨M,sm⟩ := h
  obtain ⟨a,ha⟩ := sm.2.2.2
  let A := allLines.erase a
  let B := inside M a
  have ex : ∃ W, Words M A B W := ⟨_,A,B,.refl _,.refl _,rfl⟩
  have lengths : ∀ W, Words M A B W → W.length = A.length := by
    rintro W ⟨R,C,hr,_,rfl⟩
    rw [List.length_map,hr.length_eq]
  obtain ⟨W,⟨R,C,hr,hc,rfl⟩,best⟩ := leastWord _ _ ex lengths
  have len : C.length = 8 := hc.length_eq.trans (inside_size M a ha)
  obtain ⟨D,hd,cs⟩ := outer_order M R (outside M a)
  obtain ⟨r,c,rp,cp,r0,er,ec,ed⟩ := realize_orders M a R C D hr hc hd
  refine ⟨rename M r c,rename_small M r c rp cp sm,?_,M,A,B,R,C,hr,hc,len,best,?_⟩
  · unfold Ordered Z O
    rw [rename_row M r c cp,r0,zeros_vector M r c R C er ec,ones_vector M r c R D er ed]
    exact ⟨ha,rows_sorted M A B R C hr hc best,rows_tied M A B R C hr hc len best,cs⟩
  · exact (zeros_vector M r c R C er ec).symm
end Review72
