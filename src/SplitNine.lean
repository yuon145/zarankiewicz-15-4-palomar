module
public import Tails21
public import Front21
@[expose] public section


/-! Bit 7 is saturated, and none of the first three masks use it.
All masks in the remaining eleven rows have weight three, so numeric
ordering makes the five occurrences of bit 7 a terminal block. -/
namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

theorem cut21 (T : List Nat) (opt : Optimal (3::12::21::T))
    (h : go (fun l => decide (l = 3::12::21::T)) 14 [] rowPool 40 = true) :
    ∃ (d : Nat) (S Y : List Nat), T = d::(S++Y) ∧ Y ∈ tails21 ∧ S.length = 5 ∧
      (d::S).Pairwise (· ≤ ·) ∧ (d::S) ⊆ smallRows21 := by
  obtain ⟨len,w,cap,tr⟩ := facts21 T h
  have sorted := (List.pairwise_cons.mp
    (rowSorted_tail (rowSorted_tail (from_root _ h).2.1)))
  have ord : T.Pairwise (· ≤ ·) := by
    apply List.Pairwise.imp_of_mem _ sorted.2
    intro a b ha hb le
    have u := (rowKey_le (w a ha).1 (w b hb).1).mp le
    rw [(w a ha).2,(w b hb).2] at u
    omega
  obtain ⟨X,Y,e,lo,hi⟩ := Phase74.filter_at T ord 128
  have xs : X.Sublist T := e.symm ▸ List.sublist_append_left X Y
  have ys : Y.Sublist T := e.symm ▸ List.sublist_append_right X Y
  have small : X ⊆ smallRows21 := by
    intro m hm
    have mt := xs.subset hm
    have q := List.singleton_sublist.mpr mt
    have u := (rowKey_le (by decide : 21 < 256) (w m mt).1).mp (sorted.1 m mt)
    rw [(w m mt).2,show pc 8 21 = 3 by decide] at u
    exact small_domain21 ⟨m,lo _ hm⟩ (by change 21 ≤ m; omega) (w m mt).2 (no_doubles21 T opt m mt)
      (tr 3 12 m (((q.cons 21).cons_cons 12).cons_cons 3))
      (tr 3 21 m (((q.cons_cons 21).cons 12).cons_cons 3))
      (tr 12 21 m (((q.cons_cons 21).cons_cons 12).cons 3))
  have big (m : Nat) (hm : m ∈ Y) :
      128 ≤ m ∧ m < 256 ∧ pc 8 m = 3 ∧ m ∉ doubles21 := by
    have mt := ys.subset hm
    exact ⟨hi _ hm,(w m mt).1,(w m mt).2,no_doubles21 T opt m mt⟩
  have five : Y.length = 5 := by
    have k := cap 7 (by decide)
    have ac : sm X (fun a => bit a 7) = X.length * 0 :=
      Phase74.sm_uniform X 7 0 fun a ha =>
        (by decide +kernel : ∀ m : Fin 128, bit m.val 7 = 0) ⟨a,lo a ha⟩
    have bc : sm Y (fun a => bit a 7) = Y.length * 1 :=
      Phase74.sm_uniform Y 7 1 fun a ha =>
        (by decide +kernel : ∀ m : Fin 256, 128 ≤ m.val → bit m.val 7 = 1)
          ⟨a,(big a ha).2.1⟩ (hi a ha)
    rw [e,countCol_sum,sm_cons,sm_cons,sm_cons,sm_append,ac,bc,
      show bit 3 7 = 0 by decide,show bit 12 7 = 0 by decide,show bit 21 7 = 0 by decide] at k
    omega
  have mem : Y ∈ tails21 := by
    apply tails_mem Y five big (ord.sublist ys)
    intro a b c sub
    exact tr a b c (sub.trans (ys.append_left [3,12,21]))
  rw [e,List.length_append] at len
  have pair := ord.sublist xs
  cases X with
  | nil => simp [five] at len
  | cons d S =>
    rw [List.length_cons] at len
    exact ⟨d,S,Y,e,mem,by omega,pair,small⟩

end Review74
#check @Review74.cut21
#print axioms Review74.cut21
