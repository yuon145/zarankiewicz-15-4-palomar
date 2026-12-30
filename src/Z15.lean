module
public import Std
@[expose] public section


/-!
Two structural lemmas for 15 by 15 Boolean matrices.  No enumeration or
external computation is used.  The hypotheses do NOT assert an upper
bound on the total number of ones.  This file is not the full upper bound.
-/
namespace Z15
abbrev I := Fin 15
abbrev Mat := I → I → Bool
def allLines := List.finRange 15

def total (s : List I) (f : I → Nat) : Nat := (s.map f).sum

@[simp] theorem tot_nil (f : I → Nat) : total [] f = 0 := rfl
@[simp] theorem tot_cons (x : I) (s : List I) (f : I → Nat) :
    total (x::s) f = f x + total s f := by simp [total]

theorem peel {s : List I} {i : I} (h : i ∈ s) (f : I → Nat) :
    total s f = f i + total (s.erase i) f := by
  suffices ∀ t u : List I, t.Perm u → total t f = total u f by
    simpa using this s _ (List.perm_cons_erase h)
  intro t u p
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap x y s => simp only [tot_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem upper {s : List I} {f g : I → Nat}
    (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    simp only [tot_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem tot_const (s : List I) (k : Nat) : total s (fun _ => k) = s.length * k := by
  induction s with
  | nil => simp
  | cons x s ih => rw [tot_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem tot_add (s : List I) (f g : I → Nat) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [tot_cons, ih]; omega

theorem tot_mul (s : List I) (k : Nat) (f : I → Nat) :
    total s (fun x => k * f x) = k * total s f := by
  induction s with
  | nil => simp
  | cons x s ih => rw [tot_cons, ih, tot_cons, Nat.mul_add]

theorem exchange (s t : List I) (f : I → I → Nat) :
    total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => simp [tot_const]
  | cons x s ih => simp only [tot_cons, ih, tot_add]

def bit (M : Mat) (x j : I) : Nat := if M x j then 1 else 0
def row (M : Mat) (C : List I) (x : I) := total C (bit M x)
def col (M : Mat) (R : List I) (j : I) := total R (fun x => bit M x j)
def meet (M : Mat) (C : List I) (x y : I) :=
  total C (fun j => bit M x j * bit M y j)

def PairBound (M : Mat) (R C : List I) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → meet M C x y ≤ 3

theorem diag (M : Mat) (C : List I) (x : I) : meet M C x x = row M C x := by
  have hv : ∀ j, bit M x j * bit M x j = bit M x j := by
    intro j; unfold bit; split <;> decide
  simp only [meet, row, hv]

/-- Counting ordered pairs of incident rows, including the diagonal. -/
theorem square_bound {M : Mat} {R C : List I} (nr : R.Nodup) (hb : PairBound M R C) :
    total C (fun j => col M R j * col M R j) ≤
      total C (col M R) + R.length * ((R.length - 1) * 3) := by
  have per : ∀ x ∈ R, total R (meet M C x) ≤ row M C x + (R.length - 1) * 3 := by
    intro x hx
    have hh : ∀ y ∈ R.erase x, meet M C x y ≤ 3 := by
      intro y hy
      obtain ⟨hn,hm⟩ := nr.mem_erase_iff.mp hy
      exact hb x hx y hm (Ne.symm hn)
    have b := upper (g := fun _ => 3) hh
    rw [tot_const, List.length_erase_of_mem hx] at b
    rw [peel hx, diag]
    exact Nat.add_le_add_left b _
  have point : ∀ x, total R (meet M C x) =
      total C (fun j => bit M x j * col M R j) := by
    intro x
    unfold meet
    rw [exchange R C (fun y j => bit M x j * bit M y j)]
    simp only [tot_mul, col]
  have q := upper (f := fun x => total R (meet M C x))
    (g := fun x => row M C x + (R.length - 1) * 3) per
  simp only [point, tot_add, tot_const] at q
  rw [exchange R C (fun x j => bit M x j * col M R j)] at q
  have sq : ∀ j, total R (fun x => bit M x j * col M R j) = col M R j * col M R j := by
    intro j
    simp only [Nat.mul_comm (bit M _ _) (col M R j)]
    exact tot_mul R (col M R j) (fun x => bit M x j)
  simp only [sq] at q
  unfold row at q
  rw [exchange R C (bit M)] at q
  exact q

/-- In a putative 13 × 11 residual block, remove any one row.
The ordered-pair bound on twelve rows forces the deleted row to have weight ≥ 6. -/
theorem row_min {M : Mat} {R C : List I} (nr : R.Nodup) (lr : R.length = 13)
    (lc : C.length = 11) (hc : ∀ j ∈ C, 7 ≤ col M R j)
    (hb : PairBound M R C) (x : I) (hx : x ∈ R) : 6 ≤ row M C x := by
  let S := R.erase x
  have ls : S.length = 12 := by rw [show S = R.erase x from rfl, List.length_erase_of_mem hx, lr]
  have hb' : PairBound M S C := fun a ha b hb' =>
    hb a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb')
  have cap := square_bound (nr.erase x) hb'
  rw [ls] at cap
  have unit : ∀ j ∈ C, col M S j + 42 ≤ col M S j * col M S j + 12 * bit M x j := by
    intro j hj
    have low := hc j hj
    have splitc : col M R j = bit M x j + col M S j := peel hx _
    have bit1 : bit M x j ≤ 1 := by unfold bit; split <;> decide
    by_cases h : bit M x j = 0
    · have hp := Nat.mul_le_mul_left (col M S j) (show 7 ≤ col M S j by omega)
      omega
    · have hp := Nat.mul_le_mul_left (col M S j) (show 6 ≤ col M S j by omega)
      omega
  have b := upper (f := fun j => col M S j + 42)
    (g := fun j => col M S j * col M S j + 12 * bit M x j) unit
  rw [tot_add, tot_add, tot_const, tot_mul, lc] at b
  unfold row
  unfold S at b
  omega

theorem quadratic {d : Nat} (h : 7 ≤ d) : 15*d ≤ d*d + 56 := by
  by_cases e : d = 7
  · subst d; decide
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 8 ≤ d by omega)
  rw [hk]
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- No 13 × 11 binary array has column minima seven and pair intersections ≤ 3. -/
theorem residual_impossible {M : Mat} {R C : List I} (nr : R.Nodup) (lr : R.length = 13)
    (lc : C.length = 11) (hc : ∀ j ∈ C, 7 ≤ col M R j)
    (hb : PairBound M R C) : False := by
  have big := upper (s := R) (f := fun _ => 6) (g := row M C) (row_min nr lr lc hc hb)
  rw [tot_const,lr] at big
  unfold row at big
  rw [exchange R C (bit M)] at big
  change 13 * 6 ≤ total C (col M R) at big
  have cap := square_bound nr hb
  rw [lr] at cap
  have low := upper (s := C) (f := fun j => 15 * col M R j)
    (g := fun j => col M R j * col M R j + 56) (fun j hj => quadratic (hc j hj))
  rw [tot_mul,tot_add,tot_const,lc] at low
  omega

/-- Columns used by both rows. -/
def common (M : Mat) (a b : I) : List I :=
  allLines.filter (fun j => M a j && M b j)

/-- Any four distinct rows have at most three common columns.
The first two rows select the columns; the last two test membership. -/
def NoFour (M : Mat) : Prop :=
  ∀ a b x y : I, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
    meet M (common M a b) x y ≤ 3

def ColumnMin9 (M : Mat) : Prop := ∀ j : I, 9 ≤ col M allLines j

def others (a b : I) := (allLines.erase a).erase b
theorem nodupAll : allLines.Nodup := List.nodup_finRange 15
theorem nodupOthers (a b : I) : (others a b).Nodup := (nodupAll.erase a).erase b
theorem memAll (i : I) : i ∈ allLines := List.mem_finRange i

theorem memOthers {a b x : I} : x ∈ others a b ↔ x ≠ a ∧ x ≠ b := by
  rw [others, (nodupAll.erase a).mem_erase_iff, nodupAll.mem_erase_iff]
  simp [memAll, and_comm]

theorem lengthOthers {a b : I} (ab : a ≠ b) : (others a b).length = 13 := by
  have hm := (List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)
  rw [others, List.length_erase_of_mem hm, List.length_erase_of_mem (memAll a),
      allLines, List.length_finRange]

theorem lost {M : Mat} {R : List I} {x : I} (hx : x ∈ R) (j : I) :
    col M R j ≤ col M (R.erase x) j + 1 := by
  have e : col M R j = bit M x j + col M (R.erase x) j := peel hx _
  have b : bit M x j ≤ 1 := by unfold bit; split <;> decide
  omega

theorem seven {M : Mat} {a b : I} (h : ColumnMin9 M) (ab : a ≠ b) (j : I) :
    7 ≤ col M (others a b) j := by
  have hm := (List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)
  have p := lost (M := M) (memAll a) j
  have q := lost (M := M) hm j
  have t := h j
  unfold others
  omega

theorem take_le (C : List I) (f : I → Nat) (k : Nat) :
    total (C.take k) f ≤ total C f := by
  induction C generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons, tot_cons]; exact Nat.add_le_add_left (ih k) _

theorem pair_residual {M : Mat} {a b : I} (h : NoFour M) (ab : a ≠ b) :
    PairBound M (others a b) (common M a b) := by
  intro x hx y hy xy
  obtain ⟨xa,xb⟩ := memOthers.mp hx
  obtain ⟨ya,yb⟩ := memOthers.mp hy
  exact h a b x y ab xa xb ya yb xy

/-- R1 Section 8.  Only the column lower bound is needed for this orientation. -/
theorem pair_at_most_ten (M : Mat) (h : NoFour M) (hc : ColumnMin9 M)
    (a b : I) (ab : a ≠ b) : (common M a b).length ≤ 10 := by
  apply Nat.le_of_not_gt
  intro bad
  have l := List.length_take_of_le (show 11 ≤ (common M a b).length by omega)
  apply residual_impossible (M := M) (nodupOthers a b) (lengthOthers ab) l
    (fun j _ => seven hc ab j)
  intro x hx y hy xy
  exact Nat.le_trans (take_le (common M a b) (fun j => bit M x j * bit M y j) 11)
    (pair_residual h ab x hx y hy xy)

def tripleCols (M : Mat) (a b x : I) := (common M a b).filter (M x)
theorem filter_row (M : Mat) (C : List I) (x y : I) :
    row M (C.filter (M x)) y = meet M C x y := by
  unfold row meet
  induction C with
  | nil => rfl
  | cons j C ih =>
    cases e : M x j <;> simp [List.filter, bit, e, ih]

/-- Set of residual rows and bounds for the triple case. -/
theorem triple_data {M : Mat} (h : NoFour M) (hc : ColumnMin9 M)
    {a b x : I} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    let R := (others a b).erase x
    let C := tripleCols M a b x
    R.length = 12 ∧ (∀ j ∈ C, 6 ≤ col M R j) ∧ (∀ y ∈ R, row M C y ≤ 3) := by
  have hx := memOthers.mpr (And.intro xa xb)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_erase_of_mem hx, lengthOthers ab]
  · intro j _
    have e := lost (M := M) hx j
    have s := seven hc ab j
    omega
  · intro y hy
    obtain ⟨yx,ym⟩ := (nodupOthers a b).mem_erase_iff.mp hy
    rw [tripleCols, filter_row]
    exact pair_residual h ab x hx y ym (Ne.symm yx)

theorem mass (M : Mat) (R C : List I) :
    total R (row M C) = total C (col M R) := exchange R C (bit M)

/-- R1 Section 4. -/
theorem triple_at_most_six (M : Mat) (h : NoFour M) (hc : ColumnMin9 M)
    (a b x : I) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    (tripleCols M a b x).length ≤ 6 := by
  obtain ⟨lr,hj,hy⟩ := triple_data h hc ab xa xb
  have lo := upper (f := fun _ => 6) (g := col M ((others a b).erase x)) hj
  have hi := upper (f := row M (tripleCols M a b x)) (g := fun _ => 3) hy
  rw [tot_const] at lo
  rw [tot_const, lr, mass] at hi
  omega


/-- Match the weighted definition directly with a list of common columns. -/
theorem count_bit (M : Mat) (C : List I) (y : I) :
    row M C y = (C.filter (M y)).length := by
  unfold row
  induction C with
  | nil => rfl
  | cons j C ih =>
    cases e : M y j <;> simp [List.filter, bit, e, ih, Nat.add_comm]

theorem noFour_iff (M : Mat) : NoFour M ↔
    ∀ a b x y : I, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
      ((tripleCols M a b x).filter (M y)).length ≤ 3 := by
  simp only [NoFour, tripleCols, ← count_bit, filter_row]

/-- Equality in the triple bound fixes every remaining row and every shared column. -/
theorem triple_equality (M : Mat) (h : NoFour M) (hc : ColumnMin9 M)
    (a b x : I) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b)
    (eq6 : (tripleCols M a b x).length = 6) :
    (∀ y ∈ (others a b).erase x, row M (tripleCols M a b x) y = 3) ∧
    (∀ j ∈ tripleCols M a b x, col M allLines j = 9) := by
  let R := (others a b).erase x
  let C := tripleCols M a b x
  obtain ⟨lr,hj,hy⟩ := triple_data h hc ab xa xb
  have lo := upper (f := fun _ => 6) (g := col M R) hj
  have hi := upper (f := row M C) (g := fun _ => 3) hy
  rw [tot_const, eq6] at lo
  rw [tot_const, lr, mass] at hi
  change total C (col M R) ≤ 12 * 3 at hi
  change 6 * 6 ≤ total C (col M R) at lo
  constructor
  · intro y ym
    have rest := upper (s := R.erase y) (f := row M C) (g := fun _ => 3)
      (fun z hz => hy z (List.mem_of_mem_erase hz))
    rw [tot_const, List.length_erase_of_mem ym, lr] at rest
    have all : total R (row M C) = 36 := by rw [mass]; omega
    rw [peel ym] at all
    have lim := hy y ym
    change row M C y ≤ 3 at lim
    change row M C y = 3
    unfold R at rest
    omega
  · intro j jm
    have rest := upper (s := C.erase j) (f := fun _ => 6) (g := col M R)
      (fun k hk => hj k (List.mem_of_mem_erase hk))
    rw [tot_const, List.length_erase_of_mem jm, eq6] at rest
    rw [peel jm] at hi
    unfold C at rest
    have c6 : col M R j ≤ 6 := by omega
    have p := lost (M := M) (memAll a) j
    have q := lost (M := M) ((List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)) j
    have t := lost (M := M) (memOthers.mpr (And.intro xa xb)) j
    have m := hc j
    unfold R others at c6
    unfold others at t
    omega

def weight (M : Mat) := total allLines (row M allLines)

/-- This is the required input from the 14 by 14 result, per deletion.
It is a hypothesis, not a new axiom or a derivation of the prior theorem. -/
def DeletedBound129 (M : Mat) : Prop :=
  ∀ i j : I, total (allLines.erase i) (row M (allLines.erase j)) ≤ 129

theorem deletion_ineq (M : Mat) (hw : weight M = 146) (hd : DeletedBound129 M)
    (i j : I) : 17 + bit M i j ≤ row M allLines i + col M allLines j := by
  have cap := hd i j
  have colpeel : col M allLines j = bit M i j + col M (allLines.erase i) j := peel (memAll i) _
  unfold weight at hw
  rw [peel (memAll i), mass, peel (memAll j)] at hw
  rw [mass] at cap
  omega

theorem minimum_eight (M : Mat) (hw : weight M = 146) (hd : DeletedBound129 M) :
    (∀ i, 8 ≤ row M allLines i) ∧ (∀ j, 8 ≤ col M allLines j) := by
  have l : allLines.length = 15 := List.length_finRange
  unfold weight at hw
  constructor
  · intro i
    apply Nat.le_of_not_gt
    intro h
    have q := upper (s := allLines) (f := fun _ => 10) (g := col M allLines)
      (fun j _ => by have := deletion_ineq M hw hd i j; omega)
    rw [tot_const,l] at q
    rw [mass] at hw
    omega
  · intro j
    apply Nat.le_of_not_gt
    intro h
    have q := upper (s := allLines) (f := fun _ => 10) (g := row M allLines)
      (fun i _ => by have := deletion_ineq M hw hd i j; omega)
    rw [tot_const,l] at q
    omega

theorem eight_pivot (M : Mat) (hw : weight M = 146) (hd : DeletedBound129 M)
    (i : I) (e : row M allLines i = 8) :
    ColumnMin9 M ∧ (∀ j, M i j = true → 10 ≤ col M allLines j) := by
  constructor
  · intro j
    have := deletion_ineq M hw hd i j
    omega
  · intro j hj
    have p := deletion_ineq M hw hd i j
    have one : bit M i j = 1 := by simp [bit, hj]
    omega
/-- Delete one entry, leaving all others untouched. -/
def clear (M : Mat) (i j : I) : Mat :=
  fun x y => if x = i ∧ y = j then false else M x y

theorem clear_le {M : Mat} {i j x y : I} (h : clear M i j x y = true) : M x y = true := by
  unfold clear at h
  split at h
  · contradiction
  · exact h

theorem filter_le (p q : I → Bool) (t : List I) (h : ∀ i, p i = true → q i = true) :
    (t.filter p).length ≤ (t.filter q).length := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    cases e : p x with
    | true => simp only [List.filter, e, h x e, List.length_cons]; omega
    | false =>
      cases g : q x <;> simp [List.filter, e, g] <;> omega

theorem clear_safe {M : Mat} (h : NoFour M) (i j : I) : NoFour (clear M i j) := by
  rw [noFour_iff] at h ⊢
  intro a b x y ab xa xb ya yb xy
  have old := h a b x y ab xa xb ya yb xy
  simp only [tripleCols, common, List.filter_filter] at old ⊢
  refine Nat.le_trans (filter_le _ _ _ ?_) old
  intro k hit
  simp only [Bool.and_eq_true] at hit ⊢
  exact ⟨clear_le hit.1, clear_le hit.2.1, clear_le hit.2.2.1, clear_le hit.2.2.2⟩

theorem congr_total {L : List I} {f g : I → Nat} (h : ∀ x ∈ L, f x = g x) :
    total L f = total L g :=
  by
    unfold total
    rw [List.map_congr_left h]

theorem clear_weight {M : Mat} {i j : I} (h : M i j = true) :
    weight M = weight (clear M i j) + 1 := by
  have other : total (allLines.erase i) (row M allLines) =
      total (allLines.erase i) (row (clear M i j) allLines) := by
    apply congr_total
    intro x hx
    have ne := (nodupAll.mem_erase_iff.mp hx).1
    unfold row
    apply congr_total
    intro y _
    simp [bit, clear, ne]
  have same : total (allLines.erase j) (bit M i) =
      total (allLines.erase j) (bit (clear M i j) i) := by
    apply congr_total
    intro y hy
    have ne := (nodupAll.mem_erase_iff.mp hy).1
    simp [bit, clear, ne]
  have changed : row M allLines i = row (clear M i j) allLines i + 1 := by
    unfold row
    rw [peel (memAll j) (bit M i), peel (memAll j) (bit (clear M i j) i), same]
    simp [bit, h, clear, Nat.add_comm]
  unfold weight
  rw [peel (memAll i) (row M allLines), peel (memAll i) (row (clear M i j) allLines),
    changed, other]
  omega

theorem weight_positive {M : Mat} (h : 0 < weight M) :
    ∃ i j : I, M i j = true := by
  apply Classical.byContradiction
  intro none
  have zero : ∀ i j, bit M i j = 0 := by
    intro i j
    have bad : ¬ M i j = true := fun eq => none ⟨i, j, eq⟩
    simp [bit,bad]
  have f : ∀ i, row M allLines i = 0 := by
    intro i
    unfold row
    have z : bit M i = fun _ => 0 := funext (zero i)
    rw [z, tot_const, Nat.mul_zero]
  have z : row M allLines = fun _ => 0 := funext f
  unfold weight at h
  rw [z, tot_const, Nat.mul_zero] at h
  omega

theorem trim (k d : Nat) (M : Mat) (h : NoFour M) (hw : weight M = k + d) :
    ∃ N : Mat, NoFour N ∧ weight N = k := by
  induction d generalizing M with
  | zero => exact ⟨M, h, by omega⟩
  | succ d ih =>
    obtain ⟨i,j,hit⟩ := weight_positive (M := M) (by omega)
    have smaller := clear_weight hit
    exact ih (clear M i j) (clear_safe h i j) (by omega)

/-- This equivalence reduces the target to the open exclusion step.
Neither side is asserted on its own. -/
theorem upper_iff_no_146 :
    (∀ M : Mat, NoFour M → weight M ≤ 145) ↔
    ¬ (∃ M : Mat, NoFour M ∧ weight M = 146) := by
  constructor
  · rintro limit ⟨M,h,hw⟩
    have := limit M h
    omega
  · intro impossible M h
    apply Nat.le_of_not_gt
    intro big
    exact impossible (trim 146 (weight M - 146) M h (by omega))

end Z15

#print axioms Z15.noFour_iff
#print axioms Z15.residual_impossible
#print axioms Z15.pair_at_most_ten
#print axioms Z15.triple_at_most_six
#print axioms Z15.triple_equality
#print axioms Z15.deletion_ineq
#print axioms Z15.minimum_eight
#print axioms Z15.eight_pivot
#print axioms Z15.upper_iff_no_146
