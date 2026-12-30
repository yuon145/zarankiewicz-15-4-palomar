module
public import Block73
public import Color73
@[expose] public section


/-! The first 3 rows force the fourth. Bits 0,1 and 2,3 will be
called the two low pairs. After 3,12,19 there are 14 low deficits
among 11 rows. At most one row can use the second pair, no row can
use the first pair, so there must be a row crossing the two pairs. -/
namespace Phase74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

theorem facts19 (T : List Nat)
    (h : go (fun l => decide (l = 3::12::19::T)) 14 [] rowPool 40 = true) :
    T.length = 11 ∧ (∀ m ∈ T, m < 256 ∧ pc 8 m = 3) ∧
    (∀ k, k < 8 → countCol (3::12::19::T) k = 5) ∧ Triple (3::12::19::T) := by
  obtain ⟨len,ord,bd,cols,cap,tr⟩ := from_root _ h
  have size : T.length = 11 := by simp only [List.length_cons] at len; omega
  have sub : T.Sublist (3::12::19::T) := List.sublist_append_right [3,12,19] T
  have small : ∀ m ∈ T, m < 256 := fun m hm => bd m (sub.subset hm)
  have lower : ∀ m ∈ T, 3 ≤ pc 8 m := by
    intro m hm
    have le := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail ord))).1 m hm
    exact row_mono (by decide : 19 < 256) (small m hm) le
  obtain ⟨lo,each⟩ := cost_lower 8 3 T lower
  rw [size] at lo each
  have total : cost 8 (3::12::19::T) = 7 + cost 8 T := by
    rw [cost_cons,cost_cons,cost_cons, show pc 8 3 = 2 by decide,
      show pc 8 12 = 2 by decide, show pc 8 19 = 3 by decide]
    omega
  rw [total] at cap
  refine ⟨size,?_,?_,tr⟩
  · intro m hm
    have := each m hm
    have := lower m hm
    exact ⟨small m hm,by omega⟩
  · intro k hk
    apply sm_tight (List.range 8) (countCol (3::12::19::T)) (fun _ => 5)
      (fun j hj => cols j (List.mem_range.mp hj)) _ k (List.mem_range.mpr hk)
    rw [sm_const,List.length_range,← col_total,total]
    omega

def crosses19 := [37,38,41,42,69,70,73,74,133,134,137,138]
def doubles19 := [28,44,76,140]

theorem low_test19 : ∀ m : Fin 256, pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 12 ||| m.val) → 5 ≤ pc 8 (3 ||| 19 ||| m.val) →
    m.val ∉ crosses19 →
    bit m.val 0 + bit m.val 1 + bit m.val 2 + bit m.val 3 ≤
      1 + (if m.val ∈ doubles19 then 1 else 0) := by decide +kernel

theorem cross_exists19 (T : List Nat)
    (h : go (fun l => decide (l = 3::12::19::T)) 14 [] rowPool 40 = true) :
    ∃ m ∈ T, m ∈ crosses19 := by
  obtain ⟨sz,w,full,tr⟩ := facts19 T h
  have forbid : ∀ m ∈ doubles19, ∀ n ∈ doubles19,
      pc 8 (12 ||| m ||| n) < 5 := by decide +kernel
  have lim : sm T (fun m => if m ∈ doubles19 then 1 else 0) ≤ 1 := by
    apply sum_pair _ _ (by omega)
    intro m n ms
    by_cases hm : m ∈ doubles19
    · by_cases hn : n ∈ doubles19
      · have pair := tr 12 m n (((ms.cons 19).cons_cons 12).cons 3)
        exact (Nat.not_le_of_gt (forbid m hm n hn) pair).elim
      · simp [hm,hn]
    · simp [hm]; split <;> decide
  have rest (k : Nat) (hk : k < 8) :
      bit 3 k + (bit 12 k + (bit 19 k + countCol T k)) = 5 := by
    have q := full k hk
    rw [countCol_sum,sm_cons,sm_cons,sm_cons,← countCol_sum] at q
    exact q
  have a : 1 + (0 + (1 + countCol T 0)) = 5 := rest 0 (by decide)
  have b : 1 + (0 + (1 + countCol T 1)) = 5 := rest 1 (by decide)
  have c : 0 + (1 + (0 + countCol T 2)) = 5 := rest 2 (by decide)
  have d : 0 + (1 + (0 + countCol T 3)) = 5 := rest 3 (by decide)
  apply Classical.byContradiction
  intro bad
  have bound := sm_mono (L := T)
    (f := fun m => bit m 0 + bit m 1 + bit m 2 + bit m 3)
    (g := fun m => 1 + (if m ∈ doubles19 then 1 else 0))
    (by
      intro m hm
      have q := List.singleton_sublist.mpr hm
      exact low_test19 ⟨m,(w m hm).1⟩ (w m hm).2
        (tr 3 12 m (((q.cons 19).cons_cons 12).cons_cons 3))
        (tr 3 19 m (((q.cons_cons 19).cons 12).cons_cons 3))
        (fun yes => bad ⟨m,hm,yes⟩))
  rw [sm_add,sm_add,sm_add,← countCol_sum,← countCol_sum,← countCol_sum,← countCol_sum,
      sm_add,sm_const,sz] at bound
  omega

theorem cross_perm19 (m : Nat) (hm : m ∈ crosses19) :
    ∃ J : List Nat, J.Perm (List.range 8) ∧
      remask J 3 = 3 ∧ remask J 12 = 12 ∧ remask J 19 = 19 ∧ remask J m = 37 := by
  simp only [crosses19,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0, 1, 2, 3, 4, 5, 6, 7],by decide +kernel⟩
  · exact ⟨[1, 0, 2, 3, 4, 5, 6, 7],by decide +kernel⟩
  · exact ⟨[0, 1, 3, 2, 4, 5, 6, 7],by decide +kernel⟩
  · exact ⟨[1, 0, 3, 2, 4, 5, 6, 7],by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7],by decide +kernel⟩
  · exact ⟨[1, 0, 2, 3, 4, 6, 5, 7],by decide +kernel⟩
  · exact ⟨[0, 1, 3, 2, 4, 6, 5, 7],by decide +kernel⟩
  · exact ⟨[1, 0, 3, 2, 4, 6, 5, 7],by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6],by decide +kernel⟩
  · exact ⟨[1, 0, 2, 3, 4, 7, 5, 6],by decide +kernel⟩
  · exact ⟨[0, 1, 3, 2, 4, 7, 5, 6],by decide +kernel⟩
  · exact ⟨[1, 0, 3, 2, 4, 7, 5, 6],by decide +kernel⟩

theorem no28 (U : List Nat)
    (h : go (fun l => decide (l = 3::12::19::28::U)) 14 [] rowPool 40 = true) : False := by
  obtain ⟨_,w,full,tr⟩ := facts19 (28::U) h
  have four := full 4 (by decide)
  rw [countCol_sum,sm_cons,sm_cons,sm_cons,sm_cons,← countCol_sum] at four
  change 0 + (0 + (1 + (1 + countCol U 4))) = 5 at four
  let L := U.filter (fun x => x.testBit 4)
  have size : L.length = 3 := by change countCol U 4 = 3; omega
  have sub : L.Sublist U := List.filter_sublist
  have domain : ∀ m : Fin 256, pc 8 m.val = 3 → m.val.testBit 4 = true →
      5 ≤ pc 8 (3 ||| 19 ||| m.val) → 5 ≤ pc 8 (12 ||| 28 ||| m.val) →
      m.val ∈ [112,176,208] := by decide +kernel
  have all : ∀ m ∈ L, m ∈ [112,176,208] := by
    intro m hm
    obtain ⟨mem,bit4⟩ := List.mem_filter.mp hm
    obtain ⟨bd,wt⟩ := w m (List.mem_cons_of_mem 28 mem)
    have q := List.singleton_sublist.mpr mem
    exact domain ⟨m,bd⟩ wt bit4
      (tr 3 19 m ((((q.cons 28).cons_cons 19).cons 12).cons_cons 3))
      (tr 12 28 m ((((q.cons_cons 28).cons 19).cons_cons 12).cons 3))
  have three : ∃ a b c, L = [a,b,c] := by
    match L, size with
    | [a,b,c], _ => exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,e⟩ := three
  rw [e] at sub all
  have test : ∀ i ∈ [112,176,208], ∀ j ∈ [112,176,208], ∀ k ∈ [112,176,208],
      pc 8 (i ||| j ||| k) < 5 := by decide +kernel
  exact Nat.not_le_of_gt (test a (all a (by simp)) b (all b (by simp)) c (all c (by simp)))
    (tr a b c ((((sub.cons 28).cons 19).cons 12).cons 3))

theorem force37 (d : Nat) (U : List Nat) (opt : Optimal (3::12::19::d::U))
    (h : go (fun l => decide (l = 3::12::19::d::U)) 14 [] rowPool 40 = true) : d = 37 := by
  have limit : rowKey d ≤ rowKey 37 := by
    apply Nat.le_of_not_gt
    intro strict
    obtain ⟨m,hm,cross⟩ := cross_exists19 (d::U) h
    obtain ⟨J,perm,s3,s12,s19,sm⟩ := cross_perm19 m cross
    apply optimal_relabel _ _ J opt ((((List.perm_cons_erase hm).symm.cons 19).cons 12).cons 3) perm
    simp only [List.map_cons,s3,s12,s19,sm,smaller,decide_eq_true strict]
    simp
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have low := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail ord))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, rowKey 19 ≤ rowKey x.val → rowKey x.val ≤ rowKey 37 →
      5 ≤ pc 8 (3 ||| 12 ||| x.val) → 5 ≤ pc 8 (3 ||| 19 ||| x.val) →
      x.val = 28 ∨ x.val = 37 := by decide +kernel
  have q : [d].Sublist (d::U) := List.singleton_sublist.mpr List.mem_cons_self
  rcases test ⟨d,bd d (by simp)⟩ low limit
    (tr 3 12 d (((q.cons 19).cons_cons 12).cons_cons 3))
    (tr 3 19 d (((q.cons_cons 19).cons 12).cons_cons 3)) with eq | eq
  · change d = 28 at eq
    subst d
    exact (no28 U h).elim
  · exact eq

end Phase74
