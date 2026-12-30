module
public import TenPivot
public import Mark
@[expose] public section


/-!
The exterior columns of degree ten are forced by every putative
counterexample. Four-column tests work for arbitrary mixtures of inside
and outside columns. All counts refer to positions of original indices.
-/
namespace TenOutside
open Z15 Deletion TenCount TenPivot
variable {M : Mat}

def E (M : Mat) (a : I) := (highCols M).filter (fun j => !(M a j))
def support (M : Mat) (a j : I) := (rest a).filter (fun i => M i j)

theorem E_len (h : Regular M 10 10) (a : I) (ha : row M allLines a = 10) :
    (E M a).length = 1 + row M (lowCols M) a := by
  have p : row M (highCols M) a + row M (lowCols M) a = row M allLines a :=
    column_partition h (bit M a)
  have q := partition_sum (highCols M) (M a) (fun j => !(M a j)) (fun _ => 1)
    (fun _ => rfl)
  rw [tot_const,tot_const,tot_const,highCols_len h] at q
  rw [count_bit M (highCols M) a] at p
  unfold E
  omega

theorem outside (a j : I) (hj : j ∈ E M a) : j ∉ inside M a := by
  intro hit
  have miss := (List.mem_filter.mp hj).2
  simp [(List.mem_filter.mp hit).2] at miss

theorem support_len (a j : I) (hj : j ∈ E M a) :
    (support M a j).length = 10 := by
  obtain ⟨high,miss⟩ := List.mem_filter.mp hj
  have wt := (mem_highCols j).mp high
  have eq : col M allLines j = bit M a j + col M (rest a) j := peel (memAll a) _
  have miss' : M a j = false := (Bool.not_eq_true' _).mp miss
  rw [eq,show bit M a j = 0 by simp [bit,miss'],Nat.zero_add] at wt
  exact (filter_count (rest a) (fun i => M i j)).symm.trans wt

theorem four_columns (safe : NoFour M) (j k l m : I)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    (allLines.filter (fun i => M i j && M i k && M i l && M i m)).length ≤ 3 := by
  have b := (noFour_iff _).mp (safe_transpose M safe) j k l m
    hjk hjl.symm hkl.symm hjm.symm hkm.symm hlm
  simpa only [tripleCols,common,transpose,List.filter_filter,Bool.and_assoc,
    Bool.and_comm,Bool.and_left_comm] using b

theorem four_rest (safe : NoFour M) (a j k l m : I)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    ((rest a).filter (fun i => M i j && M i k && M i l && M i m)).length ≤ 3 := by
  rw [rest,← List.erase_filter]
  exact Nat.le_trans List.length_erase_le (four_columns safe j k l m hjk hjl hjm hkl hkm hlm)

/-- For two distinct rows each common column supplies at least seven
ones off the pair, but each remaining row supplies at most five. -/
theorem pair9 (h : Regular M 10 10) (x y : I) (xy : x ≠ y) :
    (common M x y).length ≤ 9 := by
  have lo := upper (s := common M x y) (f := fun _ => 7) (g := col M (others x y))
    (fun j _ => seven h.2.1.2 xy j)
  have hi := upper (s := others x y) (f := row M (common M x y)) (g := fun _ => 5)
    (fun z hz => by
      obtain ⟨zx,zy⟩ := memOthers.mp hz
      rw [count_bit]
      exact TenLocal.global_triple5 h x y z xy zx zy)
  rw [tot_const] at lo
  rw [mass,tot_const,lengthOthers xy] at hi
  omega

theorem distinct (h : Regular M 10 10) (a j k : I)
    (hj : j ∈ E M a) (_hk : k ∈ E M a) (hjk : j ≠ k) :
    support M a j ≠ support M a k := by
  intro same
  have sub : support M a j ⊆ common (transpose M) j k := by
    intro i hi
    have hi' : i ∈ support M a k := same ▸ hi
    exact List.mem_filter.mpr ⟨memAll i,(Bool.and_eq_true _ _).mpr
      ⟨(List.mem_filter.mp hi).2,(List.mem_filter.mp hi').2⟩⟩
  have nd : (support M a j).Nodup := List.filter_sublist.nodup (nodupAll.erase a)
  have le := nd.length_le_of_subset sub
  rw [support_len a j hj] at le
  have hi := pair9 (transpose_regular h) j k hjk
  omega

theorem supports_nodup (h : Regular M 10 10) (a : I) :
    ((E M a).map (support M a)).Nodup := by
  have nd : (E M a).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {j k} hj hk hjk => distinct h a j k hj hk hjk) nd

end TenOutside
#print axioms TenOutside.E_len
#print axioms TenOutside.support_len
#print axioms TenOutside.four_rest
#print axioms TenOutside.supports_nodup
