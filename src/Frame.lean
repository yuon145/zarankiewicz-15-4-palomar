module
public import Fourteen
@[expose] public section

namespace Phase72
open Z15 Deletion Z15Review71

theorem forced_threes (T : List Nat) (lo : ∀ m ∈ T, 3 ≤ pc 8 m)
    (cap : cost 8 T ≤ 3*T.length) : ∀ m ∈ T, pc 8 m = 3 := by
  induction T with
  | nil => simp
  | cons x T ih =>
    have h := lo x List.mem_cons_self
    have ht := fun m hm => lo m (List.mem_cons_of_mem x hm)
    have hsum : 3*T.length ≤ cost 8 T := by
      have q := DM.sm_mono (L := T) (f := fun _ => 3) ht
      rw [DM.sm_const,Nat.mul_comm] at q
      exact q
    rw [cost_cons,List.length_cons] at cap
    intro m hm
    rcases List.mem_cons.mp hm with a|a
    · subst m; omega
    · exact ih ht (by omega) m a

theorem rigid_tail (M : Mat) (sm : Small M) (ord : Ordered M) (hd : DeletedBound129 M)
    (b c : Nat) (U : List Nat) (hb : pc 8 b = 2) (hc : pc 8 c = 3)
    (eq : Z M = 3 :: b :: c :: U) :
    (c :: U).length = 12 ∧ (∀ m ∈ c::U, pc 8 m = 3) ∧ (∀ m ∈ c::U, m < 256) ∧
    (∀ m ∈ c::U, c ≤ m) ∧ (∀ k, k < 8 → countCol (c::U) k ≤ 5) ∧
    (∀ m ∈ c::U, 5 ≤ pc 8 (3 ||| b ||| m)) := by
  have len : (Z M).length = 14 := by rw [Z,List.length_map,lenErase]
  obtain ⟨bd,_,cols,cap⟩ := inner_limits M sm.1.1 sm.1.2 hd ord.1
  have tr := matrix_triples M ord.1 sm.1.1
  have s := ord.2.1
  rw [eq] at bd cols cap tr s len
  have size : (c::U).length = 12 := by simp only [List.length_cons] at *; omega
  have bound : ∀ m ∈ c::U, m < 256 :=
    fun m h => bd m (List.mem_cons_of_mem 3 (List.mem_cons_of_mem b h))
  have sorted := rowSorted_tail (rowSorted_tail s)
  have le : ∀ m ∈ c::U, rowKey c ≤ rowKey m := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp sorted).1 m hm
  have low : ∀ m ∈ c::U, 3 ≤ pc 8 m := by
    intro m hm
    rw [← hc]
    exact row_mono (bound c List.mem_cons_self) (bound m hm) (le m hm)
  rw [cost_cons,cost_cons,hb,show pc 8 3 = 2 by decide] at cap
  have w := forced_threes (c::U) low (by omega)
  refine ⟨size,w,bound,?_,?_,?_⟩
  · intro m hm
    have q := (rowKey_le (bound c List.mem_cons_self) (bound m hm)).mp (le m hm)
    rw [hc,w m hm] at q
    omega
  · intro k hk
    have h := cols k hk
    have sub : (c::U).Sublist (3::b::c::U) := (List.Sublist.refl _).cons b |>.cons 3
    exact Nat.le_trans (List.Sublist.length_le (sub.filter _)) h
  · intro m hm
    exact tr 3 b m (((List.singleton_sublist.mpr hm).cons_cons b).cons_cons 3)
end Phase72
