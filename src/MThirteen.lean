module
public import NineBlock
@[expose] public section


namespace Middle
open Z15 Deletion Nine

/-- Two columns avoiding the pivot can cover only fourteen rows.
Their overlap is bounded by the general two-line theorem. -/
theorem omitted_pair {M : Mat} (safe : NoFour M) (minR : ∀ i, 9 ≤ row M allLines i)
    {a p q : I} (hp : M a p = false) (hq : M a q = false) (ne : p ≠ q) :
    col M allLines p + col M allLines q ≤ 24 := by
  have cap : meet (transpose M) allLines p q ≤ 10 := by
    rw [← filter_row,count_bit]
    change ((inside (transpose M) p).filter _).length ≤ 10
    rw [pair_inside]
    exact pair_at_most_ten _ (safe_transpose M safe) minR p q ne
  have per := upper (s := rest a) (f := fun i => bit M i p + bit M i q)
    (g := fun i => 1 + bit M i p * bit M i q)
    (fun i _ => by unfold bit; split <;> split <;> decide)
  rw [tot_add,tot_add,tot_const,show (rest a).length = 14 from lenErase a] at per
  change total allLines (fun i => bit M i p * bit M i q) ≤ 10 at cap
  unfold col
  rw [peel (memAll a),peel (memAll a)]
  rw [peel (memAll a)] at cap
  have bp : bit M a p = 0 := by simp [bit,hp]
  have bq : bit M a q = 0 := by simp [bit,hq]
  unfold rest at per
  omega

theorem case13 {M : Mat} (h : Regular M 13 13) (a : I) (ha : row M allLines a = 13) :
    ∃ C : List I, C.Nodup ∧ C.length = 12 ∧ (∀ j ∈ C, M a j = true) ∧
      101 ≤ total (Nine.rest a) (row M C) := by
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
  have high : total (outside M a) (col M allLines) ≤ 24 := by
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
      simpa using omitted_pair h.1.1 h.2.1.1 hp hq ne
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

end Middle
#print axioms Middle.case13
