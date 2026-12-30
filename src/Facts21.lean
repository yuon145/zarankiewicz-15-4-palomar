module
public import Witness21
@[expose] public section


namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

theorem facts21 (T : List Nat)
    (h : go (fun l => decide (l = 3::12::21::T)) 14 [] rowPool 40 = true) :
    T.length = 11 ∧ (∀ m ∈ T, m < 256 ∧ pc 8 m = 3) ∧
    (∀ k, k < 8 → countCol (3::12::21::T) k = 5) ∧ Triple (3::12::21::T) := by
  obtain ⟨len,ord,bd,cols,cap,tr⟩ := from_root _ h
  have size : T.length = 11 := by simp only [List.length_cons] at len; omega
  have sub : T.Sublist (3::12::21::T) := List.sublist_append_right [3,12,21] T
  have small : ∀ m ∈ T, m < 256 := fun m hm => bd m (sub.subset hm)
  have lower : ∀ m ∈ T, 3 ≤ pc 8 m := by
    intro m hm
    have le := (List.pairwise_cons.mp (rowSorted_tail (rowSorted_tail ord))).1 m hm
    exact row_mono (by decide : 21 < 256) (small m hm) le
  obtain ⟨lo,each⟩ := cost_lower 8 3 T lower
  rw [size] at lo each
  have total : cost 8 (3::12::21::T) = 7 + cost 8 T := by
    rw [cost_cons,cost_cons,cost_cons, show pc 8 3 = 2 by decide,
      show pc 8 12 = 2 by decide, show pc 8 21 = 3 by decide]
    omega
  rw [total] at cap
  refine ⟨size,?_,?_,tr⟩
  · intro m hm
    have := each m hm
    have := lower m hm
    exact ⟨small m hm,by omega⟩
  · intro k hk
    apply sm_tight (List.range 8) (countCol (3::12::21::T)) (fun _ => 5)
      (fun j hj => cols j (List.mem_range.mp hj)) _ k (List.mem_range.mpr hk)
    rw [sm_const,List.length_range,← col_total,total]
    omega

theorem no_doubles21 (T : List Nat) (opt : Optimal (3::12::21::T))
    (m : Nat) (hm : m ∈ T) : m ∉ doubles21 := by
  intro double
  obtain ⟨W,J,w,j,e⟩ := lower19 m double
  have p : (W ++ 21::T.erase m).Perm (3::12::21::T) := by
    apply (w.append_right _).trans
    have q := ((List.Perm.swap 21 m (T.erase m)).trans
      ((List.perm_cons_erase hm).symm.cons 21))
    exact (q.cons 12).cons 3
  have no := optimal_relabel _ _ J opt p j
  rw [List.map_append,e] at no
  apply no
  simp [smaller,show rowKey 19 < rowKey 21 by decide]

theorem low_count21 (T : List Nat)
    (h : go (fun l => decide (l = 3::12::21::T)) 14 [] rowPool 40 = true) :
    sm T (fun m => bit m 0 + bit m 1 + bit m 2 + bit m 3) = 14 := by
  have full := (facts21 _ h).2.2.1
  have rest (k : Nat) (hk : k < 8) :
      bit 3 k + (bit 12 k + (bit 21 k + countCol T k)) = 5 := by
    have q := full k hk
    rw [countCol_sum,sm_cons,sm_cons,sm_cons,← countCol_sum] at q
    exact q
  have a : 1 + (0 + (1 + countCol T 0)) = 5 := rest 0 (by decide)
  have b : 1 + (0 + (0 + countCol T 1)) = 5 := rest 1 (by decide)
  have c : 0 + (1 + (1 + countCol T 2)) = 5 := rest 2 (by decide)
  have d : 0 + (1 + (0 + countCol T 3)) = 5 := rest 3 (by decide)
  rw [sm_add,sm_add,sm_add,← countCol_sum,← countCol_sum,← countCol_sum,← countCol_sum]
  omega

end Review74
#print axioms Review74.facts21
#print axioms Review74.no_doubles21
#print axioms Review74.low_count21
