module
public import Facts21
@[expose] public section


/-!
Only the twelve 3-sets after the disjoint pairs are considered here.
The eleven after 21 have 14 incidences on the four low bits.
If the fourth row is larger than 38 then every crossing tail row
must be one of 42,74,138 and at most one such occurrence is possible.
-/
namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

theorem far_load21 : ∀ m : Fin 256, pc 8 m.val = 3 →
    5 ≤ pc 8 (3 ||| 12 ||| m.val) → m.val ∉ doubles21 → m.val ∉ near21 →
    bit m.val 0 + bit m.val 1 + bit m.val 2 + bit m.val 3 ≤
      1 + (if m.val ∈ far21 then 1 else 0) := by decide +kernel

theorem above38 (d : Nat) (U W V J : List Nat) (r : Nat)
    (opt : Optimal (3::12::21::d::U)) (lt : rowKey 38 < rowKey d)
    (p : (W ++ V).Perm (3::12::21::d::U)) (j : J.Perm (List.range 8))
    (e : W.map (remask J) = [3,12,21,r]) (le : rowKey r ≤ rowKey 38) : False := by
  have no := optimal_relabel _ _ J opt p j
  rw [List.map_append,e] at no
  apply no
  simp [smaller,Nat.lt_of_le_of_lt le lt]

theorem le38 (d : Nat) (U : List Nat) (opt : Optimal (3::12::21::d::U))
    (h : go (fun l => decide (l = 3::12::21::d::U)) 14 [] rowPool 40 = true) :
    rowKey d ≤ rowKey 38 := by
  apply Nat.le_of_not_gt
  intro lt
  let T := d :: U
  obtain ⟨sz,w,_,tr⟩ := facts21 T h
  have near : ∀ m ∈ T, m ∉ near21 := by
    intro m hm nn
    obtain ⟨W,J,r,w,j,e,le⟩ := near38 m nn
    apply above38 d U W (T.erase m) J r opt lt _ j e le
    exact (w.append_right _).trans ((((List.perm_cons_erase hm).symm.cons 21).cons 12).cons 3)
  have lim : sm T (fun m => if m ∈ far21 then 1 else 0) ≤ 1 := by
    apply sum_pair _ _ (by omega)
    intro m n ms
    by_cases hm : m ∈ far21
    · by_cases hn : n ∈ far21
      · obtain ⟨W,J,r,w,j,e,le⟩ := far38 m n hm hn
        obtain ⟨V,q⟩ := ms.exists_perm_append
        have p : (W ++ 21::V).Perm (3::12::21::d::U) := by
          apply (w.append_right _).trans
          have step : (m::n::21::V).Perm (21::T) :=
            ((List.Perm.swap 21 n V).cons m).trans
              ((List.Perm.swap 21 m (n::V)).trans (q.symm.cons 21))
          exact (step.cons 12).cons 3
        exact (above38 d U W _ J r opt lt p j e le).elim
      · simp [hm,hn]
    · simp [hm]; split <;> decide
  have bound := sm_mono (L := T)
    (f := fun m => bit m 0 + bit m 1 + bit m 2 + bit m 3)
    (g := fun m => 1 + (if m ∈ far21 then 1 else 0))
    (by
      intro m hm
      have q := List.singleton_sublist.mpr hm
      exact far_load21 ⟨m,(w m hm).1⟩ (w m hm).2
        (tr 3 12 m (((q.cons 21).cons_cons 12).cons_cons 3))
        (no_doubles21 T opt m hm) (near m hm))
  rw [low_count21 T h,sm_add,sm_const,sz] at bound
  omega

def fourth21 := [26,37,38]

theorem force21 (d : Nat) (U : List Nat) (opt : Optimal (3::12::21::d::U))
    (h : go (fun l => decide (l = 3::12::21::d::U)) 14 [] rowPool 40 = true) :
    d ∈ fourth21 := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have lo := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail ord))).1 d List.mem_cons_self
  have test : ∀ x : Fin 256, rowKey 21 ≤ rowKey x.val → rowKey x.val ≤ rowKey 38 →
      5 ≤ pc 8 (3 ||| 12 ||| x.val) → 5 ≤ pc 8 (3 ||| 21 ||| x.val) →
      5 ≤ pc 8 (12 ||| 21 ||| x.val) → x.val ∉ doubles21 →
      x.val ∈ fourth21 := by decide +kernel
  have q : [d].Sublist (d::U) := List.singleton_sublist.mpr List.mem_cons_self
  exact test ⟨d,bd d (by simp)⟩ lo (le38 d U opt h)
    (tr 3 12 d (((q.cons 21).cons_cons 12).cons_cons 3))
    (tr 3 21 d (((q.cons_cons 21).cons 12).cons_cons 3))
    (tr 12 21 d (((q.cons_cons 21).cons_cons 12).cons 3))
    (no_doubles21 _ opt d List.mem_cons_self)

theorem reject21 (x y : Node) (hx : x ∈ frontier 11 3 root) (hy : y ∈ children 10 x)
    (d : Nat) (rows : y.rows = [3,12,21,d]) (out : d ∉ fourth21) : Blocked 10 y := by
  intro z opt path _
  have main := to_root x y hx hy _ path
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [rows] at e
  subst z
  exact out (force21 d T opt main)

end Review74
#print axioms Review74.force21
#print axioms Review74.reject21
