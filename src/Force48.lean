module
public import Structure48
public import Six73
@[expose] public section

/-!
Prune the fourth row. If it is not a pair, at least one triple
avoids the final bit and can be moved down to at most 69.
After a 67, the only remaining triples avoiding the final bit are
76,84,88,100,104,112. They split into two classes in each of which
no two distinct occurrences are compatible.
-/
namespace Review75
open Phase72 Phase73 Review72 Review74 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem low_exists48 (T : List Nat)
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true)
    (w : ∀ m ∈ T, 3 ≤ pc 8 m) : ∃ m ∈ T, m ∈ lowTriple48 := by
  obtain ⟨len,_,bd,cols,cap,tr⟩ := from_root _ h
  have sub : T.Sublist (3::12::48::T) := List.sublist_append_right [3,12,48] T
  have rest : countCol T 7 ≤ 5 :=
    Nat.le_trans (List.Sublist.length_le (sub.filter _)) (cols 7 (by decide))
  have test : ∀ x : Fin 256, 3 ≤ pc 8 x.val →
      5 ≤ pc 8 (3 ||| 12 ||| x.val) → 5 ≤ pc 8 (3 ||| 48 ||| x.val) →
      5 ≤ pc 8 (12 ||| 48 ||| x.val) → x.val ∉ lowTriple48 →
      4 ≤ pc 8 x.val + bit x.val 7 := by decide +kernel
  apply Classical.byContradiction
  intro no
  have bound := sm_mono (L := T) (f := fun _ => 4)
    (g := fun m => pc 8 m + bit m 7)
    (by
      intro m hm
      have q := List.singleton_sublist.mpr hm
      exact test ⟨m,bd m (sub.subset hm)⟩ (w m hm)
        (tr 3 12 m (((q.cons 48).cons_cons 12).cons_cons 3))
        (tr 3 48 m (((q.cons_cons 48).cons 12).cons_cons 3))
        (tr 12 48 m (((q.cons_cons 48).cons_cons 12).cons 3))
        (fun yes => no ⟨m,hm,yes⟩))
  rw [sm_const,sm_add,← countCol_sum] at bound
  rw [cost_cons,cost_cons,cost_cons] at cap
  change 2 + (2 + (2 + sm T (pc 8))) ≤ 40 at cap
  simp only [List.length_cons] at len
  omega

def classA48 : List Nat := [76,84,88]
def classB48 : List Nat := [100,104,112]
def hit48 (L : List Nat) (m : Nat) := if m ∈ L then 1 else 0

theorem forbid6748 (T : List Nat)
    (h : go (fun l => decide (l = 3::12::48::67::T)) 14 [] rowPool 40 = true) : False := by
  obtain ⟨len,ord,bd,cols,cap,tr⟩ := from_root _ h
  have sub : T.Sublist (3::12::48::67::T) := List.sublist_append_right [3,12,48,67] T
  have rest : countCol T 7 ≤ 5 :=
    Nat.le_trans (List.Sublist.length_le (sub.filter _)) (cols 7 (by decide))
  have low := (List.pairwise_cons.mp (rowSorted_tail
    (rowSorted_tail (rowSorted_tail ord)))).1
  simp only [List.length_cons] at len
  have ban : ∀ L ∈ [classA48,classB48], ∀ x ∈ L, ∀ y ∈ L,
      5 ≤ pc 8 (12 ||| x ||| y) → 5 ≤ pc 8 (48 ||| x ||| y) → False := by decide +kernel
  have lim : ∀ L ∈ [classA48,classB48], sm T (hit48 L) ≤ 1 := by
    intro L hl
    apply sum_pair _ _ (by omega)
    intro x y xy
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · exact (ban L hl x hx y hy
          (tr 12 x y ((((xy.cons 67).cons 48).cons_cons 12).cons 3))
          (tr 48 x y ((((xy.cons 67).cons_cons 48).cons 12).cons 3))).elim
      · simp [hit48,hx,hy]
    · simp [hit48,hx]; split <;> decide
  have test : ∀ x : Fin 256, rowKey 67 ≤ rowKey x.val →
      5 ≤ pc 8 (3 ||| 67 ||| x.val) →
      4 ≤ pc 8 x.val + bit x.val 7 + hit48 classA48 x.val + hit48 classB48 x.val :=
    by decide +kernel
  have bound := sm_mono (L := T) (f := fun _ => 4)
    (g := fun m => pc 8 m + bit m 7 + hit48 classA48 m + hit48 classB48 m)
    (by
      intro m hm
      have q := List.singleton_sublist.mpr hm
      exact test ⟨m,bd m (sub.subset hm)⟩ (low m hm)
        (tr 3 67 m ((((q.cons_cons 67).cons 48).cons 12).cons_cons 3)))
  rw [sm_const,sm_add,sm_add,sm_add,← countCol_sum] at bound
  rw [cost_cons,cost_cons,cost_cons,cost_cons] at cap
  change 2 + (2 + (2 + (3 + sm T (pc 8)))) ≤ 40 at cap
  have := lim classA48 (by decide)
  have := lim classB48 (by decide)
  omega

theorem force48 (d : Nat) (T : List Nat) (opt : Optimal (3::12::48::d::T))
    (h : go (fun l => decide (l = 3::12::48::d::T)) 14 [] rowPool 40 = true) :
    d ∈ [21,69,192] := by
  by_cases light : pc 8 d ≤ 2
  · rw [pairOnly48 _ _ opt h light]
    decide
  have limit : rowKey d ≤ rowKey 69 := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨m,hm,cm⟩ := low_exists48 (d::T) h (remaining48 d T [3,12,48] h light)
    obtain ⟨W,J,r,w,j,e,le⟩ := lowerTriple48 m cm
    apply optimal_relabel _ _ J opt ((w.append_right ((d::T).erase m)).trans
      ((((List.perm_cons_erase hm).symm.cons 48).cons 12).cons 3)) j
    rw [List.map_append,e]
    simp [smaller,Nat.lt_of_le_of_lt le lt]
  obtain ⟨_,_,bd,_,_,tr⟩ := from_root _ h
  have test : ∀ x : Fin 256, ¬ pc 8 x.val ≤ 2 → rowKey x.val ≤ rowKey 69 →
      5 ≤ pc 8 (3 ||| 12 ||| x.val) → 5 ≤ pc 8 (3 ||| 48 ||| x.val) →
      5 ≤ pc 8 (12 ||| 48 ||| x.val) → x.val ∈ lowTriple48 := by decide +kernel
  have q : [d].Sublist (d::T) := List.singleton_sublist.mpr List.mem_cons_self
  have m : d ∈ lowTriple48 := test ⟨d,bd d (by simp)⟩ light limit
    (tr 3 12 d (((q.cons 48).cons_cons 12).cons_cons 3))
    (tr 3 48 d (((q.cons_cons 48).cons 12).cons_cons 3))
    (tr 12 48 d (((q.cons_cons 48).cons_cons 12).cons 3))
  have test2 : ∀ x ∈ lowTriple48, rowKey x ≤ rowKey 69 →
      x = 21 ∨ x = 67 ∨ x = 69 ∨
      ∃ J : List Nat, J.Perm (List.range 8) ∧
        [3,12,48,x].map (remask J) = [3,12,48,21] ∧ rowKey 21 < rowKey x := by
    simp only [lowTriple48,List.mem_cons,List.not_mem_nil,or_false]
    intro x hx bound
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨[1,0,2,3,4,5,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[0,1,3,2,4,5,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[1,0,3,2,4,5,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[0,1,2,3,5,4,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[1,0,2,3,5,4,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[0,1,3,2,5,4,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[1,0,3,2,5,4,6,7],by decide +kernel⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    all_goals exfalso; revert bound; decide +kernel
  rcases test2 d m limit with rfl | rfl | rfl | ⟨J,j,e,lt⟩
  · decide
  · exact (forbid6748 T h).elim
  · decide
  · exfalso
    apply optimal_relabel _ _ J opt (List.Perm.refl _) j
    change smaller ((([3,12,48,d] ++ T).map (remask J)).map rowKey) _ = true
    rw [List.map_append,e]
    simp [smaller,lt]

theorem no_child48 (d : Nat) (hd : d ∈ [67,193])
    (x : Node) (hx : x ∈ frontier 11 3 root) (y : Node) (hy : y ∈ children 10 x)
    (eq : y.rows = [3,12,48,d]) : Blocked 10 y := by
  intro L opt path _
  have h := (frontier_eq (fun l => decide (l = L)) 11 3 root).symm.trans
    (List.any_eq_true.mpr ⟨x,hx,Review73.lift_step x y 10 hy _ path⟩)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact (by decide : ∀ m ∈ [67,193], m ∉ [21,69,192]) d hd (force48 _ _ opt h)
end Review75
#print axioms Review75.force48
#print axioms Review75.no_child48
