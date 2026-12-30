module
public import Pivot
@[expose] public section


/-!
A degree cap of eleven on the columns sharpens the pair bound to nine.
The proof uses the first and second moments of column counts in just
four residual rows of weight six. No enumeration is needed.
-/
namespace Nine
open Z15 Deletion

/-- Bound the mass removed by a filter via a pointwise cap. -/
theorem filter_loss (R : List I) (p : I → Bool) (f : I → Nat) (cap : Nat)
    (hf : ∀ i, f i ≤ cap) :
    total R f + (R.filter p).length * cap ≤ total (R.filter p) f + R.length * cap := by
  induction R with
  | nil => simp
  | cons x xs ih =>
    have le := hf x
    cases ex : p x <;> simp only [List.filter, ex, List.length_cons,
      tot_cons, Nat.succ_mul] <;> omega

/-- Four rows of weight six in the ten shared columns are impossible.
A column met by any of them has global degree exactly nine, otherwise
its degree is at most eleven. This sharper information in the quadratic
bound saves a separate disjointness argument for the missing triples. -/
theorem no_four_sixes {M : Mat} {a b : I} {T : List I}
    (safe : NoFour M) (minC : ColumnMin9 M) (cap : ∀ j, col M allLines j ≤ 11)
    (ab : a ≠ b) (lc : (common M a b).length = 10)
    (big : 91 ≤ total (common M a b) (col M allLines))
    (nt : T.Nodup) (lt : T.length = 4)
    (ht : ∀ x ∈ T, x ∈ others a b ∧ row M (common M a b) x = 6) : False := by
  let C := common M a b
  have pb : PairBound M T C := fun x hx y hy =>
    pair_residual safe ab x (ht x hx).1 y (ht y hy).1
  have sq := square_bound nt pb
  have cnt : total C (col M T) = 24 := by
    rw [← mass, congr_total (g := fun _ => 6) (fun x hx => (ht x hx).2), tot_const, lt]
  rw [lt, cnt] at sq
  have onCol (j : I) (hj : j ∈ C) :
      5 * col M T j + col M allLines j ≤ col M T j * col M T j + 15 := by
    by_cases full : col M allLines j = 9
    · have h := quadraticSmall (col M T j)
      omega
    · have z : col M T j = 0 := by
        unfold col
        rw [congr_total (g := fun _ => 0) ?_, tot_const, Nat.mul_zero]
        intro x hx
        obtain ⟨mem,eq⟩ := ht x hx
        obtain ⟨xa,xb⟩ := memOthers.mp mem
        rw [count_bit] at eq
        have ne : M x j ≠ true := fun hit =>
          full ((triple_equality M safe minC a b x ab xa xb eq).2 j
            (List.mem_filter.mpr ⟨hj,hit⟩))
        simp [bit,ne]
      rw [z]
      have := cap j
      omega
  have lin := upper (s := C)
    (f := fun j => 5 * col M T j + col M allLines j)
    (g := fun j => col M T j * col M T j + 15) onCol
  change C.length = 10 at lc
  change 91 ≤ total C (col M allLines) at big
  rw [tot_add, tot_mul, tot_add, tot_const, lc, cnt] at lin
  omega

/-- Any pair of distinct rows in a putative degree-eleven counterexample
has at most nine common columns. Only column bounds and total mass enter. -/
theorem common_cap {M : Mat} (h : Regular M 11 11) {a b : I} (ab : a ≠ b) :
    (common M a b).length ≤ 9 := by
  have safe := h.1.1
  have minC := h.2.1.2
  have cap := h.2.2.2.2
  apply Nat.le_of_not_gt
  intro contrary
  let C := common M a b
  let R := others a b
  have lc : C.length = 10 :=
    Nat.le_antisymm (pair_at_most_ten M safe minC a b ab) contrary
  have lr : R.length = 13 := lengthOthers ab
  have big : 91 ≤ total C (col M allLines) := by
    have q := filter_loss allLines (fun j => M a j && M b j) (col M allLines) 11 cap
    change total allLines (col M allLines) + C.length * 11 ≤
      total C (col M allLines) + allLines.length * 11 at q
    rw [← mass, lc, show allLines.length = 15 from List.length_finRange] at q
    change weight M + 10 * 11 ≤ _ at q
    rw [h.1.2] at q
    omega
  have residual : 71 ≤ total R (row M C) := by
    have m : b ∈ allLines.erase a := (List.mem_erase_of_ne ab.symm).mpr (memAll b)
    have low (j : I) (_ : j ∈ C) : col M allLines j ≤ col M R j + 2 := by
      have x := lost (M := M) (memAll a) j
      have y := lost (M := M) m j
      unfold R others
      omega
    have s := upper (s := C) (f := col M allLines) (g := fun j => col M R j + 2) low
    rw [tot_add,tot_const,lc] at s
    rw [mass]
    omega
  have limit (x : I) (hx : x ∈ R) : row M C x ≤ 6 := by
    obtain ⟨xa,xb⟩ := memOthers.mp hx
    rw [count_bit]
    exact triple_at_most_six M safe minC a b x ab xa xb
  let p := fun x => row M C x == 6
  have s := upper (s := R) (f := row M C) (g := fun x => 5 + if p x then 1 else 0)
    (fun x hx => by
      have := limit x hx
      simp only [p, beq_iff_eq]
      split <;> omega)
  rw [tot_add,tot_const,lr,filter_count] at s
  have four : 4 ≤ (R.filter p).length := by omega
  let T := (R.filter p).take 4
  have nt : T.Nodup := (List.take_sublist 4 _).nodup (List.filter_sublist.nodup (nodupOthers a b))
  apply no_four_sixes safe minC cap ab lc big nt (List.length_take_of_le four)
  intro x hx
  obtain ⟨m,e⟩ := List.mem_filter.mp (List.mem_of_mem_take hx)
  exact ⟨m, beq_iff_eq.mp e⟩

end Nine
#print axioms Nine.common_cap
