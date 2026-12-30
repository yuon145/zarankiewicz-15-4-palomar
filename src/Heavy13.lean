module
public import Middle9
public import PairTen
@[expose] public section


namespace PairTen
open Z15 Deletion Nine

/-- Two columns avoiding the pivot can cover only fourteen rows.
Their overlap is bounded by the general two-line theorem. -/
theorem omitted_pair {M : Mat} (h : Regular M 12 13)
    {a p q : I} (hp : M a p = false) (hq : M a q = false) (ne : p ≠ q) :
    col M allLines p + col M allLines q ≤ 23 := by
  have cap : meet (transpose M) allLines p q ≤ 9 := by
    rw [← filter_row,count_bit]
    change ((inside (transpose M) p).filter _).length ≤ 9
    rw [pair_inside]
    exact common_cap (Middle.flip h) ne
  have per := upper (s := rest a) (f := fun i => bit M i p + bit M i q)
    (g := fun i => 1 + bit M i p * bit M i q)
    (fun i _ => by unfold bit; split <;> split <;> decide)
  rw [tot_add,tot_add,tot_const,show (rest a).length = 14 from lenErase a] at per
  change total allLines (fun i => bit M i p * bit M i q) ≤ 9 at cap
  unfold col
  rw [peel (memAll a),peel (memAll a)]
  rw [peel (memAll a)] at cap
  have bp : bit M a p = 0 := by simp [bit,hp]
  have bq : bit M a q = 0 := by simp [bit,hq]
  unfold rest at per
  omega

theorem case13 {M : Mat} (h : Regular M 12 13) (a : I) (ha : row M allLines a = 13) :
    ∃ C : List I, C.Nodup ∧ C.length = 12 ∧ (∀ j ∈ C, M a j = true) ∧
      102 ≤ total (Nine.rest a) (row M C) := by
  have li : (inside M a).length = 13 := (count_bit M allLines a).symm.trans ha
  have lo : (outside M a).length = 2 := by
    have p := partition allLines (M a) (fun _ => 1)
    rw [tot_const,tot_const,tot_const,show allLines.length = 15 from List.length_finRange] at p
    unfold inside at li
    unfold outside
    omega
  have low := upper (s := outside M a) (f := fun _ => 9) (g := col M allLines)
    (fun j _ => h.2.1.2 j)
  rw [tot_const,lo] at low
  have high : total (outside M a) (col M allLines) ≤ 23 := by
    have nd : (outside M a).Nodup := List.filter_sublist.nodup nodupAll
    cases eq : outside M a with
    | nil => rw [eq] at lo; contradiction
    | cons p t =>
      rw [eq,List.length_cons] at lo
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
      have hp := (mem_out M a p).mp (by rw [eq]; simp)
      have hq := (mem_out M a q).mp (by rw [eq]; simp)
      rw [eq] at nd
      have ne : p ≠ q := by simpa using nd
      simpa using omitted_pair h hp hq ne
  have bal : total (inside M a) (col M allLines) + total (outside M a) (col M allLines) =
      146 := (partition allLines (M a) (col M allLines)).trans
        ((mass M allLines allLines).symm.trans h.1.2)
  have pick : ∃ j ∈ inside M a, col M allLines j ≤ 9 := by
    apply Classical.byContradiction
    intro bad
    have too := upper (s := inside M a) (f := fun _ => 10) (g := col M allLines)
      (fun j hj => Nat.le_of_not_gt (fun lt => bad ⟨j,hj,by omega⟩))
    rw [tot_const,li] at too
    omega
  obtain ⟨j,hj,small⟩ := pick
  let C := (inside M a).erase j
  have len : C.length = 12 := by rw [show C = _ from rfl,List.length_erase_of_mem hj,li]
  have sub : ∀ k ∈ C, k ∈ inside M a := fun _ hk => List.mem_of_mem_erase hk
  have nd : (inside M a).Nodup := List.filter_sublist.nodup nodupAll
  refine ⟨C,nd.erase _,len,fun k hk => (List.mem_filter.mp (sub k hk)).2,?_⟩
  have eq := congr_total (L := C) (f := col M allLines) (g := fun k => 1 + col M (rest a) k)
    (fun k hk => inside_incidence M a k (sub k hk))
  rw [peel hj] at bal
  rw [tot_add,tot_const,len,← mass M (rest a) C] at eq
  unfold C at eq ⊢
  omega

def Heavy (M : Mat) : Prop :=
  ∃ a : I, ∃ C : List I, C.Nodup ∧ C.length = 11 ∧
    (∀ j ∈ C, M a j = true) ∧ 94 ≤ total (rest a) (row M C)

theorem drop_one {M : Mat} {a : I} {C : List I}
    (n : C.Nodup) (len : C.length = 12) (occ : ∀ j ∈ C, M a j = true)
    (t : 102 ≤ total (rest a) (row M C)) : Heavy M := by
  rw [mass] at t
  by_cases low : ∃ j ∈ C, col M (rest a) j ≤ 8
  · obtain ⟨j,hj,lo⟩ := low
    refine ⟨a,C.erase j,n.erase j,by rw [List.length_erase_of_mem hj,len],
      fun i hi => occ i (List.mem_of_mem_erase hi),?_⟩
    rw [peel hj] at t
    rw [mass]
    omega
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil C (show C ≠ [] by intro e; simp [e] at len)
  have l : (C.erase j).length = 11 := by rw [List.length_erase_of_mem hj,len]
  refine ⟨a,C.erase j,n.erase j,l,fun i hi => occ i (List.mem_of_mem_erase hi),?_⟩
  have le := upper (s:=C.erase j) (f:=fun _ => 9) (g:=col M (rest a)) (by
    intro i hi
    exact Nat.le_of_not_gt fun e => low ⟨i,List.mem_of_mem_erase hi,by omega⟩)
  rw [tot_const,l] at le
  rw [mass]
  omega

theorem heavy13 {M : Mat} (h : Regular M 12 13) (a : I) (ha : row M allLines a = 13) :
    Heavy M := by
  obtain ⟨C,n,l,o,w⟩ := case13 h a ha
  exact drop_one n l o w
end PairTen
#print axioms PairTen.case13

#print axioms PairTen.heavy13
