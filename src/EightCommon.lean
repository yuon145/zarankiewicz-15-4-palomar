module
public import Pivot
@[expose] public section


/-! A 13-by-8 residual block with column degrees at most 8 and row-pair
intersection at most 3 has at most 60 entries equal to one. -/
namespace EightCommon
open Z15 Deletion

theorem row_cap {M : Mat} {R C : List I} (nr : R.Nodup) (lr : R.length = 13)
    (lc : C.length = 8) (cap : ∀ j ∈ C, col M R j ≤ 8)
    (big : 61 ≤ total C (col M R)) (pb : PairBound M R C)
    (x : I) (hx : x ∈ R) : row M C x ≤ 5 := by
  have s := upper (s := R.erase x) (f := meet M C x) (g := fun _ => 3)
    (fun y hy => pb x hx y (List.mem_of_mem_erase hy) (Ne.symm (nr.mem_erase_iff.mp hy).1))
  rw [tot_const, List.length_erase_of_mem hx, lr] at s
  have id : total R (meet M C x) = total C (fun j => bit M x j * col M R j) := by
    unfold meet
    rw [exchange R C (fun y j => bit M x j * bit M y j)]
    simp only [tot_mul, col]
  have lo := upper (s := C) (f := fun j => col M R j + 8 * bit M x j)
    (g := fun j => 8 + bit M x j * col M R j) (by
      intro j hj
      have h := cap j hj
      cases a : M x j <;> simp [bit,a] <;> omega)
  rw [tot_add,tot_add,tot_const,lc,tot_mul,← id,peel hx,diag] at lo
  unfold row at *
  omega

/-- At most three rows of weight 5 or more can miss any one of the eight columns. -/
theorem miss_cap {M : Mat} {T C : List I} (nt : T.Nodup)
    (lc : C.length = 8) (pb : PairBound M T C)
    (heavy : ∀ x ∈ T, 5 ≤ row M C x) (j : I) (hj : j ∈ C) :
    T.length ≤ col M T j + 3 := by
  let p := fun x => !(M x j)
  have splitT : col M T j + (T.filter p).length = T.length := by
    have e : total T (fun x => bit M x j + if p x then 1 else 0) =
        total T (fun _ => 1) := by
      apply congr_total
      intro x _
      cases h : M x j <;> simp [p,bit,h]
    rw [tot_add,filter_count,tot_const,Nat.mul_one] at e
    exact e
  apply Nat.le_of_not_gt
  intro bad
  have four : 4 ≤ (T.filter p).length := by omega
  let U := (T.filter p).take 4
  have nu : U.Nodup := (List.take_sublist 4 _).nodup (List.filter_sublist.nodup nt)
  have sub : ∀ x ∈ U, x ∈ T ∧ bit M x j = 0 := by
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp (List.mem_of_mem_take hx)
    refine ⟨a,?_⟩
    cases h : M x j
    · simp [bit,h]
    · simp [p,h] at b
  have len : (C.erase j).length = 7 := by rw [List.length_erase_of_mem hj,lc]
  apply high_four_impossible (M := M) nu (List.length_take_of_le four) len
  · intro x hx y hy hxy
    have h := pb x (sub x hx).1 y (sub y hy).1 hxy
    unfold meet at h ⊢
    rw [peel hj] at h
    omega
  · intro x hx
    have h := heavy x (sub x hx).1
    unfold row at h ⊢
    rw [peel hj,(sub x hx).2] at h
    omega

theorem bound60 {M : Mat} {R C : List I} (nr : R.Nodup) (lr : R.length = 13)
    (lc : C.length = 8) (cap : ∀ j ∈ C, col M R j ≤ 8)
    (pb : PairBound M R C) : total C (col M R) ≤ 60 := by
  apply Nat.le_of_not_gt
  intro big
  let p := fun x => decide (5 ≤ row M C x)
  let T := R.filter p
  have sub : ∀ x ∈ T, x ∈ R ∧ 5 ≤ row M C x := by
    intro x hx
    obtain ⟨h,h'⟩ := List.mem_filter.mp hx
    exact ⟨h, of_decide_eq_true h'⟩
  have hi := upper (s := R) (f := row M C) (g := fun x => 4 + if p x then 1 else 0)
    (fun x hx => by
      have := row_cap nr lr lc cap big pb x hx
      simp only [p, decide_eq_true_eq]
      split <;> omega)
  rw [mass,tot_add,tot_const,lr,filter_count] at hi
  have nine : 9 ≤ T.length := by change 9 ≤ (R.filter p).length; omega
  have hT : PairBound M T C :=
    fun x hx y hy => pb x (sub x hx).1 y (sub y hy).1
  have a := upper (s := C) (f := fun _ => T.length) (g := fun j => col M T j + 3)
    (miss_cap (List.filter_sublist.nodup nr) lc hT (fun x hx => (sub x hx).2))
  rw [tot_const,tot_add,tot_const,lc,←mass] at a
  have b := upper (s := T) (f := row M C) (g := fun _ => 5)
    (fun x hx => row_cap nr lr lc cap big pb x (sub x hx).1)
  rw [tot_const] at b
  omega

/-- For any two distinct rows and any 8 shared columns the column-degree
sum on these columns is at most 76, provided every column has degree ≤ 10. -/
theorem common76 {M : Mat} (safe : NoFour M) (cap : ∀ j, col M allLines j ≤ 10)
    {a b : I} (ab : a ≠ b) (b8 : 8 ≤ (common M a b).length) :
    total ((common M a b).take 8) (col M allLines) ≤ 76 := by
  let C := (common M a b).take 8
  have len : C.length = 8 := List.length_take_of_le b8
  have eq : ∀ j ∈ C, col M allLines j = col M (others a b) j + 2 := by
    intro j hj
    have e := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2
    have hb := (List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)
    unfold col others
    rw [peel (memAll a),peel hb]
    simp only [bit,e.1,e.2,ite_true]
    omega
  have p : PairBound M (others a b) C := by
    intro x hx y hy xy
    exact Nat.le_trans (take_le (common M a b) (fun j => bit M x j * bit M y j) 8)
      (pair_residual safe ab x hx y hy xy)
  have cp : ∀ j ∈ C, col M (others a b) j ≤ 8 := by
    intro j hj
    have := eq j hj
    have := cap j
    omega
  have q := bound60 (nodupOthers a b) (lengthOthers ab) len cp p
  have h := congr_total (f := col M allLines) (g := fun j => col M (others a b) j + 2) eq
  rw [tot_add,tot_const,len] at h
  change total C (col M allLines) ≤ 76
  omega

end EightCommon
#print axioms EightCommon.common76
