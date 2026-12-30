module
public import Color73
public import Relabel73
@[expose] public section


/-! A four-column deficit bound at [3,5,25,41,50].
The nine remaining rows have eleven deficits on bits 0..3. Thus one
row has at least two there. Reindexing bits 6 and 7 if necessary,
this row can be moved to the sixth position with key at most that of 76. -/
namespace Review73
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

theorem stats_six (T : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::50::T)) 14 [] rowPool 40 = true) :
    T.length = 9 ∧ (∀ m ∈ T, m < 256 ∧ pc 8 m = 3 ∧ 50 ≤ m ∧ 5 ≤ pc 8 (3 ||| 5 ||| m)) ∧
    (∀ k, k < 8 → countCol (3::5::25::41::50::T) k = 5) := by
  obtain ⟨len,sorted,bd,cols,cap,tr⟩ := from_root _ h
  have size : T.length = 9 := by simp only [List.length_cons] at len; omega
  have sub : T.Sublist (3::5::25::41::50::T) := List.sublist_append_right [3,5,25,41,50] T
  have small : ∀ m ∈ T, m < 256 := fun m hm => bd m (sub.subset hm)
  have s : RowSorted (50::T) := rowSorted_suffix (P := [3,5,25,41]) sorted
  have le : ∀ m ∈ T, rowKey 50 ≤ rowKey m := (List.pairwise_cons.mp s).1
  have lower : ∀ m ∈ T, 3 ≤ pc 8 m := fun m hm =>
    row_mono (by decide : 50 < 256) (small m hm) (le m hm)
  obtain ⟨lo,each⟩ := cost_lower 8 3 T lower
  rw [size] at lo each
  have total : cost 8 (3::5::25::41::50::T) = 13 + cost 8 T := by
    rw [show 3::5::25::41::50::T = [3,5,25,41,50] ++ T from rfl,cost_append]
    rfl
  rw [total] at cap
  refine ⟨size,?_,?_⟩
  · intro m hm
    have w : pc 8 m = 3 := by have := each m hm; have := lower m hm; omega
    have k := (rowKey_le (by decide : 50 < 256) (small m hm)).mp (le m hm)
    rw [show pc 8 50 = 3 by decide,w] at k
    refine ⟨small m hm,w,by omega,?_⟩
    exact tr 3 5 m ((((((List.singleton_sublist.mpr hm).cons 50).cons 41).cons 25).cons_cons 5).cons_cons 3)
  · intro k hk
    apply sm_tight (List.range 8) (countCol (3::5::25::41::50::T)) (fun _ => 5)
      (fun j hj => cols j (List.mem_range.mp hj)) _ k (List.mem_range.mpr hk)
    rw [sm_const,List.length_range,← col_total,total]
    omega

private theorem low_load : ∀ m : Fin 256, pc 8 m.val = 3 → 50 ≤ m.val →
    5 ≤ pc 8 (3 ||| 5 ||| m.val) → m.val ∉ [73,74,76,137,138,140] →
    bit m.val 0 + bit m.val 1 + bit m.val 2 + bit m.val 3 ≤ 1 := by decide +kernel

theorem low_needed (T : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::50::T)) 14 [] rowPool 40 = true) :
    ∃ m ∈ T, m ∈ [73,74,76,137,138,140] := by
  obtain ⟨size,types,full⟩ := stats_six T h
  apply Classical.byContradiction
  intro none
  have hi := sm_mono (L := T) (f := fun m => bit m 0 + bit m 1 + bit m 2 + bit m 3)
    (g := fun _ => 1) (by
      intro m hm
      obtain ⟨b,w,g,tr⟩ := types m hm
      exact low_load ⟨m,b⟩ w g tr (fun yes => none ⟨m,hm,yes⟩))
  have eq (k : Nat) (hk : k < 8) :
      sm [3,5,25,41,50] (fun m => bit m k) + sm T (fun m => bit m k) = 5 := by
    rw [← sm_append,← countCol_sum]
    exact full k hk
  have a := eq 0 (by decide)
  have b := eq 1 (by decide)
  have c := eq 2 (by decide)
  have d := eq 3 (by decide)
  change 4 + sm T (fun m => bit m 0) = 5 at a
  change 2 + sm T (fun m => bit m 1) = 5 at b
  change 1 + sm T (fun m => bit m 2) = 5 at c
  change 2 + sm T (fun m => bit m 3) = 5 at d
  simp only [sm_add,sm_const,size] at hi
  omega

private theorem relabel_low (m : Nat) (hm : m ∈ [73,74,76,137,138,140]) :
    ∃ J, J.Perm (List.range 8) ∧ remask J 3 = 3 ∧ remask J 5 = 5 ∧
      remask J 25 = 25 ∧ remask J 41 = 41 ∧ remask J 50 = 50 ∧ rowKey (remask J m) ≤ rowKey 76 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨[0,1,2,3,4,5,6,7], by decide +kernel⟩
                  | exact ⟨[0,1,2,3,4,5,7,6], by decide +kernel⟩

theorem six_le (f : Nat) (U : List Nat)
    (opt : Optimal (3::5::25::41::50::f::U))
    (h : go (fun L => decide (L = 3::5::25::41::50::f::U)) 14 [] rowPool 40 = true) :
    rowKey f ≤ rowKey 76 := by
  obtain ⟨m,hm,small⟩ := low_needed (f::U) h
  obtain ⟨J,j,a,b,c,d,e,le⟩ := relabel_low m small
  apply Nat.le_of_not_gt
  intro bad
  have lt := Nat.lt_of_le_of_lt le bad
  have p := (List.perm_cons_erase hm).symm
  apply optimal_relabel _ _ J opt (((((p.cons 50).cons 41).cons 25).cons 5).cons 3) j
  simp only [List.map_cons,a,b,c,d,e,smaller,decide_eq_true lt]
  simp

theorem small_six (f : Nat) (U : List Nat)
    (opt : Optimal (3::5::25::41::50::f::U))
    (h : go (fun L => decide (L = 3::5::25::41::50::f::U)) 14 [] rowPool 40 = true) :
    f ∈ [52,73,74,76] := by
  obtain ⟨b,w,lo,tr⟩ := (stats_six _ h).2.1 f List.mem_cons_self
  have hi := (rowKey_le b (by decide : 76 < 256)).mp (six_le f U opt h)
  rw [w,show pc 8 76 = 3 by decide] at hi
  have t := (from_root _ h).2.2.2.2.2
  have q : [50,f].Sublist (50::f::U) := (List.singleton_sublist.mpr List.mem_cons_self).cons_cons 50
  have r : [25,41,f].Sublist (3::5::25::41::50::f::U) :=
    (((((List.singleton_sublist.mpr List.mem_cons_self).cons 50).cons_cons 41).cons_cons 25).cons 5).cons 3
  have u := t 3 50 f ((((q.cons 41).cons 25).cons 5).cons_cons 3)
  have test : ∀ x : Fin 77, pc 8 x.val = 3 → 50 ≤ x.val → 5 ≤ pc 8 (3 ||| 5 ||| x.val) →
      5 ≤ pc 8 (3 ||| 50 ||| x.val) → 5 ≤ pc 8 (25 ||| 41 ||| x.val) →
      x.val ∈ [52,73,74,76] := by decide +kernel
  exact test ⟨f,by omega⟩ w lo tr u (t 25 41 f r)

end Review73
#print axioms Review73.small_six
