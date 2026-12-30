module
public import Split
@[expose] public section


/-! The row mask generator in degree8.cpp starts with at least two missing
positions. This file verifies that particular restriction, independently of
the generator. It does not justify its symmetry pruning or its final count. -/
namespace Deletion

open Z15

theorem quadraticSmall (d : Nat) : 5*d ≤ d*d + 6 := by
  by_cases h : 3 ≤ d
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases e with rfl | rfl | rfl <;> decide

theorem high_four_impossible {M : Mat} {C T : List I} (nt : T.Nodup)
    (lt : T.length = 4) (lc : C.length = 7) (hb : PairBound M T C)
    (hr : ∀ x ∈ T, 5 ≤ row M C x) : False := by
  have cap := square_bound nt hb
  rw [lt] at cap
  have minTotal := upper (s := T) (f := fun _ => 5) (g := row M C) hr
  rw [mass, tot_const, lt] at minTotal
  have lo := upper (s := C) (f := fun j => 5 * col M T j)
    (g := fun j => col M T j * col M T j + 6) (fun j _ => quadraticSmall _)
  rw [tot_add, tot_mul, tot_const, lc] at lo
  omega

theorem residual_row_le_five {M : Mat} {R C : List I}
    (nr : R.Nodup) (lr : R.length = 13) (hc : ∀ j ∈ C, 8 ≤ col M R j)
    (hb : PairBound M R C) (x : I) (hx : x ∈ R) : row M C x ≤ 5 := by
  have hsum := upper (s := R.erase x) (f := meet M C x) (g := fun _ => 3)
    (fun y hy => hb x hx y (List.mem_of_mem_erase hy) (Ne.symm (nr.mem_erase_iff.mp hy).1))
  rw [tot_const,List.length_erase_of_mem hx,lr] at hsum
  have e : total R (meet M C x) = total C (fun j => bit M x j * col M R j) := by
    unfold meet
    rw [exchange R C (fun y j => bit M x j * bit M y j)]
    simp only [tot_mul, col]
  rw [peel hx, diag] at e
  have lo := upper (s := C) (f := fun j => 8 * bit M x j)
    (g := fun j => bit M x j * col M R j)
    (fun j hj => by rw [Nat.mul_comm 8]; exact Nat.mul_le_mul_left _ (hc j hj))
  rw [tot_mul] at lo
  change 8 * row M C x ≤ _ at lo
  omega

theorem filter_count (R : List I) (p : I → Bool) :
    total R (fun x => if p x then 1 else 0) = (R.filter p).length := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    cases e : p x <;> simp [List.filter, e, ih, Nat.add_comm]

theorem residual_seven_impossible {M : Mat} {R C : List I}
    (nr : R.Nodup) (lr : R.length = 13) (lc : C.length = 7)
    (hc : ∀ j ∈ C, 8 ≤ col M R j) (hb : PairBound M R C) : False := by
  let p := fun x => decide (5 ≤ row M C x)
  have lo := upper (s := C) (f := fun _ => 8) (g := col M R) hc
  rw [tot_const,lc,← mass] at lo
  have hi := upper (s := R) (f := row M C) (g := fun x => 4 + if p x then 1 else 0)
    (fun x hx => by
      have := residual_row_le_five nr lr hc hb x hx
      simp only [p,decide_eq_true_eq]
      split <;> omega)
  rw [tot_add,tot_const,lr,filter_count] at hi
  have four : 4 ≤ (R.filter p).length := by omega
  let T := (R.filter p).take 4
  have nt : T.Nodup := (List.take_sublist 4 _).nodup (List.filter_sublist.nodup nr)
  have sub : ∀ x ∈ T, x ∈ R ∧ 5 ≤ row M C x := by
    intro x hx
    obtain ⟨h1,h2⟩ := List.mem_filter.mp (List.mem_of_mem_take hx)
    exact ⟨h1, of_decide_eq_true h2⟩
  exact high_four_impossible (M := M) nt (List.length_take_of_le four) lc
    (fun x hx y hy => hb x (sub x hx).1 y (sub y hy).1) (fun x hx => (sub x hx).2)

theorem pivot_common_le_six (M : Mat) (safe : NoFour M)
    (hw : weight M = 146) (hd : DeletedBound129 M) (a : I) (ha : row M allLines a = 8)
    (b : I) (ab : a ≠ b) : (common M a b).length ≤ 6 := by
  apply Nat.le_of_not_gt
  intro bad
  have len := List.length_take_of_le (show 7 ≤ (common M a b).length by omega)
  apply residual_seven_impossible (M := M) (nodupOthers a b) (lengthOthers ab) len
  · intro j hj
    have e : M a j = true :=
      (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2).1
    have h := (eight_pivot M hw hd a ha).2 j e
    have t := lost (M := M) (memAll a) j
    have q := lost (M := M) ((List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)) j
    unfold others
    omega
  · intro x hx y hy xy
    exact Nat.le_trans (take_le (common M a b) (fun j => bit M x j * bit M y j) 7)
      (pair_residual safe ab x hx y hy xy)

end Deletion
