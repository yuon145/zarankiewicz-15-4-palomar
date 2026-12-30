module
public import Force37
@[expose] public section


/-! Fourteen low deficits plus four more on bit 4 leave at least
seven 3-sets having two bits below 5. Group by the single high bit.
Some group has at least three rows. The middle two adjacent pair tests
against 3 and 12 already force a matching and an edge to bit 4. -/
namespace Phase74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

def bin5 := [37,38,41,42,44,52,56]
def bin6 := [69,70,73,74,76,84,88]
def bin7 := [133,134,137,138,140,148,152]
def inBin (B : List Nat) (x : Nat) := if x ∈ B then 1 else 0

theorem bin_weight : ∀ m : Fin 256, rowKey 37 ≤ rowKey m.val → pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 19 ||| m.val) →
    bit m.val 0 + bit m.val 1 + bit m.val 2 + bit m.val 3 + bit m.val 4 ≤
      1 + inBin bin5 m.val + inBin bin6 m.val + inBin bin7 m.val := by
  decide +kernel

theorem large_bin (U : List Nat)
    (h : go (fun l => decide (l = 3::12::19::37::U)) 14 [] rowPool 40 = true) :
    ∃ B ∈ [bin5,bin6,bin7], 3 ≤ sm (37::U) (inBin B) := by
  let T := 37::U
  obtain ⟨sz,w,full,tr⟩ := facts19 T h
  have ord := (from_root _ h).2.1
  have bound := sm_mono (L := T)
    (f := fun m => bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 4)
    (g := fun m => 1 + inBin bin5 m + inBin bin6 m + inBin bin7 m)
    (by
      intro m hm
      have le : rowKey 37 ≤ rowKey m := by
        rcases List.mem_cons.mp hm with rfl | hu
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail
            (rowSorted_tail ord)))).1 m hu
      exact bin_weight ⟨m,(w m hm).1⟩ le (w m hm).2
        (tr 3 19 m ((((List.singleton_sublist.mpr hm).cons_cons 19).cons 12).cons_cons 3)))
  have rest (k : Nat) (hk : k < 8) :
      bit 3 k + (bit 12 k + (bit 19 k + countCol T k)) = 5 := by
    have q := full k hk
    rw [countCol_sum,sm_cons,sm_cons,sm_cons,← countCol_sum] at q
    exact q
  have a : 1 + (0 + (1 + countCol T 0)) = 5 := rest 0 (by decide)
  have b : 1 + (0 + (1 + countCol T 1)) = 5 := rest 1 (by decide)
  have c : 0 + (1 + (0 + countCol T 2)) = 5 := rest 2 (by decide)
  have d : 0 + (1 + (0 + countCol T 3)) = 5 := rest 3 (by decide)
  have e : 0 + (0 + (1 + countCol T 4)) = 5 := rest 4 (by decide)
  rw [sm_add,sm_add,sm_add,sm_add,← countCol_sum,← countCol_sum,← countCol_sum,
    ← countCol_sum,← countCol_sum,sm_add,sm_add,sm_add,sm_const,sz] at bound
  by_cases c5 : 3 ≤ sm T (inBin bin5)
  · exact ⟨bin5,by simp,c5⟩
  by_cases c6 : 3 ≤ sm T (inBin bin6)
  · exact ⟨bin6,by simp,c6⟩
  exact ⟨bin7,by simp,show 3 ≤ sm T (inBin bin7) by omega⟩

theorem bin_sublist (T B : List Nat) (h : 3 ≤ sm T (inBin B)) :
    ∃ a b c, [a,b,c].Sublist T ∧ a ∈ B ∧ b ∈ B ∧ c ∈ B := by
  let p := fun m => B.contains m
  have exactLen (L : List Nat) : sm L (inBin B) = (L.filter p).length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [sm_cons,ih]
      by_cases ha : a ∈ B <;> simp [p,inBin,ha,Nat.add_comm]
  rw [exactLen] at h
  let W := (T.filter p).take 3
  have len : W.length = 3 := (List.length_take).trans (Nat.min_eq_left h)
  have eq : ∃ a b c, W = [a,b,c] := by
    match W, len with
    | [a,b,c], _ => exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,e⟩ := eq
  have sub : W.Sublist (T.filter p) := List.take_sublist _ _
  rw [e] at sub
  have each (m : Nat) (hm : m ∈ [a,b,c]) : m ∈ B := by
    simpa [p] using (List.mem_filter.mp (sub.subset hm)).2
  exact ⟨a,b,c,sub.trans List.filter_sublist,each _ (by simp),each _ (by simp),each _ (by simp)⟩

def matching19 : List (Nat × Nat × Nat) :=
  [(37,42,52),(37,42,56),(38,41,52),(38,41,56),
   (69,74,84),(69,74,88),(70,73,84),(70,73,88),
   (133,138,148),(133,138,152),(134,137,148),(134,137,152)]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 1024 in
theorem matching_test : ∀ B ∈ [bin5,bin6,bin7], ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
    rowKey a ≤ rowKey b → rowKey b ≤ rowKey c →
    5 ≤ pc 8 (3 ||| a ||| b) → 5 ≤ pc 8 (3 ||| b ||| c) →
    5 ≤ pc 8 (12 ||| a ||| b) → 5 ≤ pc 8 (12 ||| b ||| c) →
    (a,b,c) ∈ matching19 := by
  intro B hB
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl <;> decide +kernel

theorem matching_perm (a b c : Nat) (mem : (a,b,c) ∈ matching19) :
    ∃ J W : List Nat, J.Perm (List.range 8) ∧ W.Perm [a,b,c] ∧
      (3::12::19::W).map (remask J) = [3,12,19,37,42,52] := by
  simp only [matching19,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨[0, 1, 2, 3, 4, 5, 6, 7],[37, 42, 52],by decide +kernel⟩
  · exact ⟨[1, 0, 3, 2, 4, 5, 6, 7],[42, 37, 56],by decide +kernel⟩
  · exact ⟨[1, 0, 2, 3, 4, 5, 6, 7],[38, 41, 52],by decide +kernel⟩
  · exact ⟨[0, 1, 3, 2, 4, 5, 6, 7],[41, 38, 56],by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 6, 5, 7],[69, 74, 84],by decide +kernel⟩
  · exact ⟨[1, 0, 3, 2, 4, 6, 5, 7],[74, 69, 88],by decide +kernel⟩
  · exact ⟨[1, 0, 2, 3, 4, 6, 5, 7],[70, 73, 84],by decide +kernel⟩
  · exact ⟨[0, 1, 3, 2, 4, 6, 5, 7],[73, 70, 88],by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 4, 7, 5, 6],[133, 138, 148],by decide +kernel⟩
  · exact ⟨[1, 0, 3, 2, 4, 7, 5, 6],[138, 133, 152],by decide +kernel⟩
  · exact ⟨[1, 0, 2, 3, 4, 7, 5, 6],[134, 137, 148],by decide +kernel⟩
  · exact ⟨[0, 1, 3, 2, 4, 7, 5, 6],[137, 134, 152],by decide +kernel⟩

theorem matching_exists (U : List Nat)
    (h : go (fun l => decide (l = 3::12::19::37::U)) 14 [] rowPool 40 = true) :
    ∃ W V J : List Nat, (W ++ V).Perm (3::12::19::37::U) ∧ J.Perm (List.range 8) ∧
      W.map (remask J) = [3,12,19,37,42,52] := by
  obtain ⟨B,hB,num⟩ := large_bin U h
  obtain ⟨a,b,c,sub,ha,hb,hc⟩ := bin_sublist (37::U) B num
  obtain ⟨_,ord,_,_,_,tr⟩ := from_root _ h
  have sorted : RowSorted [a,b,c] :=
    List.Pairwise.sublist sub (rowSorted_tail (rowSorted_tail (rowSorted_tail ord)))
  have ab : [a,b].Sublist (37::U) := (List.sublist_append_left [a,b] [c]).trans sub
  have bc : [b,c].Sublist (37::U) := (List.sublist_cons_self a [b,c]).trans sub
  have matched := matching_test B hB a ha b hb c hc
    ((List.pairwise_cons.mp sorted).1 b (by simp))
    ((List.pairwise_cons.mp (rowSorted_tail sorted)).1 c (by simp))
    (tr 3 a b (((ab.cons 19).cons 12).cons_cons 3))
    (tr 3 b c (((bc.cons 19).cons 12).cons_cons 3))
    (tr 12 a b (((ab.cons 19).cons_cons 12).cons 3))
    (tr 12 b c (((bc.cons 19).cons_cons 12).cons 3))
  obtain ⟨J,W,j,p,eq⟩ := matching_perm a b c matched
  obtain ⟨V,q⟩ := sub.exists_perm_append
  exact ⟨3::12::19::W,V,J,((((p.append_right V).trans q.symm).cons 19).cons 12).cons 3,j,eq⟩

theorem force52 (d e f : Nat) (U : List Nat)
    (opt : Optimal (3::12::19::d::e::f::U))
    (h : go (fun l => decide (l = 3::12::19::d::e::f::U)) 14 [] rowPool 40 = true) :
    d = 37 ∧ e = 42 ∧ f = 52 := by
  have hd := force37 d (e::f::U) opt h
  subst d
  obtain ⟨W,V,J,p,j,eq⟩ := matching_exists (e::f::U) h
  have nlt := optimal_relabel _ _ J opt p j
  rw [List.map_append,eq] at nlt
  simp only [List.cons_append,List.nil_append,List.map_cons] at nlt
  have le : rowKey e ≤ rowKey 42 := by
    apply Nat.le_of_not_gt
    intro lt
    apply nlt
    simp [smaller,lt]
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have o := rowSorted_tail (rowSorted_tail (rowSorted_tail ord))
  have lo := (List.pairwise_cons.mp o).1 e List.mem_cons_self
  have test5 : ∀ x : Fin 256, rowKey 37 ≤ rowKey x.val → rowKey x.val ≤ rowKey 42 →
      5 ≤ pc 8 (3 ||| 37 ||| x.val) → 5 ≤ pc 8 (12 ||| 37 ||| x.val) → x.val = 42 := by
    decide +kernel
  have q : [37,e].Sublist (37::e::f::U) :=
    (List.sublist_append_left [37,e] (f::U))
  have he : e = 42 := test5 ⟨e,bd e (by simp)⟩ lo le
    (tr 3 37 e (((q.cons 19).cons 12).cons_cons 3))
    (tr 12 37 e (((q.cons 19).cons_cons 12).cons 3))
  subst e
  have lf : rowKey f ≤ rowKey 52 := by
    apply Nat.le_of_not_gt
    intro lt
    apply nlt
    simp [smaller,lt]
  have lo' := (List.pairwise_cons.mp (rowSorted_tail o)).1 f List.mem_cons_self
  have test6 : ∀ x : Fin 256, rowKey 42 ≤ rowKey x.val → rowKey x.val ≤ rowKey 52 →
      5 ≤ pc 8 (3 ||| 19 ||| x.val) → 5 ≤ pc 8 (12 ||| 42 ||| x.val) → x.val = 52 := by
    decide +kernel
  have s : [f].Sublist (f::U) := List.singleton_sublist.mpr List.mem_cons_self
  exact ⟨rfl,rfl,test6 ⟨f,bd f (by simp)⟩ lo' lf
    (tr 3 19 f (((((s.cons 42).cons 37).cons_cons 19).cons 12).cons_cons 3))
    (tr 12 42 f (((((s.cons_cons 42).cons 37).cons 19).cons_cons 12).cons 3))⟩

end Phase74
