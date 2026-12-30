module
public import ThreePivot
@[expose] public section


/-!
When all high rows contain at least three low columns and the same holds
after transposition, the low by low block is a matching of size exactly three.
No enumeration is required.
-/
namespace TenCount
open Z15 Deletion
variable {M : Mat}

theorem column_partition (h : Regular M 10 10) (f : I → Nat) :
    total (highCols M) f + total (lowCols M) f = total allLines f := by
  apply partition_sum
  intro j
  have lo := h.2.1.2 j
  have hi := h.2.2.2.2 j
  have e : col M allLines j = 9 ∨ col M allLines j = 10 := by omega
  rcases e with e|e <;> rw [e] <;> decide

/-- Any two rows meet in at most six columns of degree 10. -/
theorem high_common_six (h : Regular M 10 10) (a b : I) (ab : a ≠ b) :
    meet M (highCols M) a b ≤ 6 := by
  let C := (common M a b).filter (fun j => col M allLines j == 10)
  have eq : meet M (highCols M) a b = C.length := by
    rw [← filter_row, row_filter_cols]
    simp only [highCols,C,common,List.filter_filter,Bool.and_assoc,Bool.and_comm,
      Bool.and_left_comm]
  rw [eq]
  apply Nat.le_of_not_gt
  intro bad
  have len := List.length_take_of_le (show 7 ≤ C.length from bad)
  apply residual_seven_impossible (M := M) (nodupOthers a b) (lengthOthers ab) len
  · intro j hj
    have high : col M allLines j = 10 :=
      beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2
    have e := lost (M := M) (memAll a) j
    have f := lost (M := M) ((List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)) j
    unfold others
    omega
  · intro x hx y hy xy
    apply Nat.le_trans (take_le C (fun j => bit M x j * bit M y j) 7)
    apply Nat.le_trans (filter_total_le (common M a b) _ _)
    exact pair_residual h.1.1 ab x hx y hy xy

/-- Two distinct rows cannot together have more than 17 ones on high columns. -/
theorem high_pair_cap (h : Regular M 10 10) (a b : I) (ab : a ≠ b) :
    row M (highCols M) a + row M (highCols M) b ≤ 17 := by
  have le := upper (s := highCols M) (f := fun j => bit M a j + bit M b j)
    (g := fun j => 1 + bit M a j * bit M b j)
    (fun j _ => by
      unfold bit
      cases M a j <;> cases M b j <;> decide)
  rw [tot_add,tot_add,tot_const,highCols_len h] at le
  change row M (highCols M) a + row M (highCols M) b ≤
    11 * 1 + meet M (highCols M) a b at le
  have cap := high_common_six h a b ab
  omega

theorem hits_low (h : Regular M 10 10) (a b : I) (ab : a ≠ b) :
    row M allLines a + row M allLines b ≤
      17 + row M (lowCols M) a + row M (lowCols M) b := by
  have pa : row M (highCols M) a + row M (lowCols M) a = row M allLines a :=
    column_partition h (bit M a)
  have pb : row M (highCols M) b + row M (lowCols M) b = row M allLines b :=
    column_partition h (bit M b)
  have cap := high_pair_cap h a b ab
  omega

theorem rigid_rows (h : Regular M 10 10)
    (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i) :
    total (lowRows M) (row M (lowCols M)) = 3 ∧
    (∀ i, row M allLines i = 9 → row M (lowCols M) i ≤ 1) ∧
    (∀ i, row M allLines i = 10 → row M (lowCols M) i = 3) := by
  let f := row M (lowCols M)
  have split : total (highRows M) f + total (lowRows M) f = 36 :=
    (row_partition h f).trans (lowCols_mass h)
  have minH := upper (s := highRows M) (f := fun _ => 3) (g := f)
    (fun i hi => hr i ((mem_highRows _).mp hi))
  rw [tot_const,highRows_len h] at minH
  have emptyLow : ∃ i, i ∈ lowRows M ∧ f i = 0 := by
    apply Classical.byContradiction
    intro bad
    have le := upper (s := lowRows M) (f := fun _ => 1) (g := f)
      (fun i hi => by
        have ne : f i ≠ 0 := fun e => bad ⟨i,hi,e⟩
        omega)
    rw [tot_const,lowRows_len h] at le
    omega
  obtain ⟨x,hx,zx⟩ := emptyLow
  have nd : (lowRows M).Nodup := List.filter_sublist.nodup nodupAll
  have othersHit (i : I) (hi : i ∈ (lowRows M).erase x) : 1 ≤ f i := by
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hi
    have pair := hits_low h i x ne
    rw [(mem_lowRows i).mp mem,(mem_lowRows x).mp hx] at pair
    change 9 + 9 ≤ 17 + f i + f x at pair
    omega
  have len : ((lowRows M).erase x).length = 3 := by
    rw [List.length_erase_of_mem hx,lowRows_len h]
  have sum := upper (f := fun _ => 1) (g := f) othersHit
  rw [tot_const,len] at sum
  have lo := peel hx f
  have eq : total (lowRows M) f = 3 := by omega
  refine ⟨eq,?_,?_⟩
  · intro i hi
    change f i ≤ 1
    by_cases same : i = x
    · rw [same,zx]
      decide
    have mem := nd.mem_erase_iff.mpr ⟨same,(mem_lowRows i).mpr hi⟩
    have rest := upper (s := ((lowRows M).erase x).erase i)
      (f := fun _ => 1) (g := f) (fun y hy => othersHit y (List.mem_of_mem_erase hy))
    rw [tot_const,List.length_erase_of_mem mem,len] at rest
    rw [peel mem] at lo
    omega
  · intro i hi
    change f i = 3
    have mem := (mem_highRows i).mpr hi
    have rest := upper (s := (highRows M).erase i) (f := fun _ => 3) (g := f)
      (fun y hy => hr y ((mem_highRows y).mp (List.mem_of_mem_erase hy)))
    rw [tot_const,List.length_erase_of_mem mem,highRows_len h] at rest
    have le : 3 ≤ f i := hr i hi
    rw [peel mem] at split
    omega

theorem rigid (h : Regular M 10 10)
    (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i)
    (hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j) :
    total (lowRows M) (row M (lowCols M)) = 3 ∧
    (∀ i, row M allLines i = 9 → row M (lowCols M) i ≤ 1) ∧
    (∀ j, col M allLines j = 9 → col M (lowRows M) j ≤ 1) ∧
    (∀ i, row M allLines i = 10 → row M (lowCols M) i = 3) ∧
    (∀ j, col M allLines j = 10 → col M (lowRows M) j = 3) := by
  have count := (count_transpose M).trans h.1.2
  have ht : Regular (transpose M) 10 10 :=
    ⟨⟨safe_transpose M h.1.1,count⟩,⟨h.2.1.2,h.2.1.1⟩,
     exceeds9 _ count,⟨h.2.2.2.2,h.2.2.2.1⟩⟩
  obtain ⟨e,L,H⟩ := rigid_rows h hr
  obtain ⟨_,L',H'⟩ := rigid_rows ht hc
  exact ⟨e,L,L',H,H'⟩

end TenCount
