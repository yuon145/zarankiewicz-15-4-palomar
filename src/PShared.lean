module
public import NineCore
public import PMatrix
@[expose] public section


/-!
A degree budget for ANY chosen subset of the columns occupied by two
rows. Every claim in this file is invariant under row and column order.
The set C need not exhaust the common neighbourhood.
-/
namespace Ten
open Z15 Deletion

structure Shared (M : Mat) (a b : I) (C : List I) : Prop where
  safe : NoFour M
  low : ColumnMin9 M
  ab : a ≠ b
  nc : C.Nodup
  sub : C ⊆ common M a b

variable {M : Mat} {a b : I} {R T C : List I}

theorem Shared.pairs (h : Shared M a b C) : PairBound M (others a b) C := by
  intro x hx y hy xy
  apply Nat.le_trans _ (pair_residual h.safe h.ab x hx y hy xy)
  rw [← filter_row,count_bit,← filter_row,count_bit]
  apply (List.filter_sublist.nodup (List.filter_sublist.nodup h.nc)).length_le_of_subset
  intro j hj
  obtain ⟨m,c⟩ := List.mem_filter.mp hj
  obtain ⟨n,d⟩ := List.mem_filter.mp m
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h.sub n,d⟩,c⟩

theorem Shared.six (h : Shared M a b C) {x : I} (hx : x ∈ others a b) :
    row M C x ≤ (tripleCols M a b x).length ∧ (tripleCols M a b x).length ≤ 6 := by
  obtain ⟨xa,xb⟩ := memOthers.mp hx
  refine ⟨?_,triple_at_most_six M h.safe h.low a b x h.ab xa xb⟩
  rw [count_bit]
  apply (List.filter_sublist.nodup h.nc).length_le_of_subset
  exact fun _ hj => List.mem_filter.mpr ⟨h.sub (List.mem_filter.mp hj).1,(List.mem_filter.mp hj).2⟩

theorem Shared.six_low (h : Shared M a b C) {x : I} (hx : x ∈ others a b)
    (eq : row M C x = 6) {j : I} (hj : j ∈ C) (hit : M x j = true) :
    col M allLines j = 9 := by
  obtain ⟨xa,xb⟩ := memOthers.mp hx
  have m := h.six hx
  exact (triple_equality _ h.safe h.low _ _ _ h.ab xa xb (by omega)).2 j
    (List.mem_filter.mpr ⟨h.sub hj,hit⟩)

theorem Shared.balance (h : Shared M a b C) :
    total C (col M allLines) = C.length * 2 + total (others a b) (row M C) := by
  rw [congr_total (g:=fun j => 2 + col M (others a b) j)
    (fun j hj => Nine.K_fullCol M h.ab j (h.sub hj)),tot_add,tot_const,mass]

theorem take_wts (M : Mat) (R C : List I) (nr : R.Nodup) (w k : Nat)
    (sz : k ≤ (R.filter fun i => row M C i == w).length) :
    ∃ T : List I, T.Nodup ∧ T.length = k ∧ T ⊆ R ∧ ∀ i ∈ T, row M C i = w := by
  refine ⟨(R.filter fun i => row M C i == w).take k,
    (List.take_sublist _ _).nodup (List.filter_sublist.nodup nr),
    List.length_take_of_le sz,?_,?_⟩
  · exact fun _ hi => (List.mem_filter.mp (List.mem_of_mem_take hi)).1
  · exact fun _ hi => beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).2

theorem wt_sixes (h : Shared M a b C) :
    total (others a b) (row M C) ≤
      65 + ((others a b).filter fun i => row M C i == 6).length := by
  have s := upper (s := others a b) (f := row M C)
    (g := fun x => 5 + if row M C x == 6 then 1 else 0)
    (fun x hx => by
      have := h.six hx
      simp only [beq_iff_eq]
      split <;> omega)
  rw [tot_add,tot_const,lengthOthers h.ab,filter_count] at s
  exact s

theorem quad3 (d : Nat) : 3*d ≤ d*d + 2 := by
  by_cases h : 2 ≤ d
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have e : d = 0 ∨ d = 1 := by omega
    rcases e with rfl | rfl <;> decide

theorem missing_column_bound (nt : T.Nodup) (hb : PairBound M T C)
    (j : I) (hj : j ∈ C) (z : col M T j = 0) (p q : Nat)
    (quad : ∀ d : Nat, p*d ≤ d*d + q) :
    p * total C (col M T) ≤ total C (col M T) +
      T.length * ((T.length - 1) * 3) + (C.length - 1) * q := by
  have cap := square_bound nt hb
  have e := upper (s:=C.erase j) (f:=fun k => p * col M T k)
    (g:=fun k => col M T k * col M T k + q) (fun k _ => quad _)
  rw [tot_mul,tot_add,tot_const,List.length_erase_of_mem hj] at e
  rw [peel hj,peel hj (col M T),z,Nat.zero_mul,Nat.zero_add,Nat.zero_add] at cap
  rw [peel hj,z,Nat.zero_add]
  exact Nat.le_trans e (Nat.add_le_add_right cap _)

theorem Shared.sixes_avoid (h : Shared M a b C) {j : I} (hj : j ∈ C)
    (high : 9 < col M allLines j) (k : Nat)
    (sz : k ≤ ((others a b).filter fun i => row M C i == 6).length) :
    ∃ T : List I, T.Nodup ∧ T.length = k ∧ PairBound M T C ∧
      col M T j = 0 ∧ total C (col M T) = k * 6 := by
  obtain ⟨T,n,l,s,w⟩ := take_wts M _ C (nodupOthers a b) 6 k sz
  refine ⟨T,n,l,fun x hx y hy => h.pairs x (s hx) y (s hy),?_,?_⟩
  · unfold col
    rw [congr_total (g := fun _ => 0) ?_,tot_const,Nat.mul_zero]
    intro x hx
    have no : M x j ≠ true := fun hit => Nat.ne_of_gt high (h.six_low (s hx) (w x hx) hj hit)
    simp [bit,no]
  · rw [← mass,congr_total (g:=fun _ => 6) w,tot_const,l]

/-- Ten shared positions force all ten columns to have degree 9. -/
theorem Shared.ten (h : Shared M a b C) (lc : C.length = 10) (j : I) (hj : j ∈ C) :
    col M allLines j = 9 := by
  have low := h.low j
  apply Classical.byContradiction
  intro no
  have high : 9 < col M allLines j := by omega
  have lowtot := upper (s:=C) (f:=fun _ => 9) (g:=col M allLines) (fun i _ => h.low i)
  rw [tot_const,lc,h.balance,lc] at lowtot
  have wt := wt_sixes h
  obtain ⟨T,n,l,p,z,t⟩ := h.sixes_avoid hj high 5 (by omega)
  have bound := missing_column_bound n p j hj z 5 6 quadraticSmall
  rw [t,l,lc] at bound
  omega

theorem Shared.nine (h : Shared M a b C) (lc : C.length = 9) :
    total C (col M allLines) ≤ 84 := by
  by_cases large : ∃ j ∈ C, 9 < col M allLines j
  · obtain ⟨j,hj,high⟩ := large
    have wt := wt_sixes h
    by_cases many : 2 ≤ ((others a b).filter fun i => row M C i == 6).length
    · obtain ⟨T,n,l,p,z,t⟩ := h.sixes_avoid hj high 2 many
      have bound := missing_column_bound n p j hj z 3 2 quad3
      rw [t,l,lc] at bound
      omega
    · rw [h.balance,lc]
      omega
  · have q := upper (s:=C) (f:=col M allLines) (g:=fun _ => 9)
      (fun i hi => Nat.le_of_not_gt fun high => large ⟨i,hi,high⟩)
    rw [tot_const,lc] at q
    omega

theorem high_shared (safe : NoFour M) (low : ColumnMin9 M)
    (ab : a ≠ b) {j : I} (aj : M a j = true) (bj : M b j = true)
    (hj : 9 < col M allLines j) : (common M a b).length ≤ 9 := by
  have lim := pair_at_most_ten M safe low a b ab
  apply Nat.le_of_not_gt
  intro no
  have h : Shared M a b (common M a b) :=
    ⟨safe,low,ab,List.filter_sublist.nodup nodupAll,fun _ t => t⟩
  exact Nat.ne_of_gt hj (h.ten (by omega) j
    (List.mem_filter.mpr ⟨memAll j,(Bool.and_eq_true _ _).mpr ⟨aj,bj⟩⟩))

theorem high_shared_col (safe : NoFour M) (low : ∀ i, 9 ≤ row M allLines i)
    {i j : I} (ij : i ≠ j) (ai : M a i = true) (aj : M a j = true)
    (ha : 9 < row M allLines a) : (common (transpose M) i j).length ≤ 9 :=
  high_shared (safe_transpose M safe) low ij (j:=a) ai aj ha

/-- Nine five-rows in eight columns would leave a column untouched in at
least four of the rows. Four five-rows require more than seven columns. -/
theorem fives_eight (nr : R.Nodup) (lc : C.length = 8) (pb : PairBound M R C) :
    (R.filter fun i => row M C i == 5).length ≤ 8 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨T,n,l,s,w⟩ := take_wts M R C nr 5 9 big
  have wt : total C (col M T) = 45 := by
    rw [← mass,congr_total (g:=fun _ => 5) w,tot_const,l]
  have m : ∃ j ∈ C, col M T j ≤ 5 := by
    apply Classical.byContradiction
    intro no
    have b := upper (s:=C) (f:=fun _ => 6) (g:=col M T) (fun i hi =>
      Nat.le_of_not_gt fun t => no ⟨i,hi,by omega⟩)
    rw [tot_const,lc,wt] at b
    omega
  obtain ⟨j,hj,lo⟩ := m
  let U := T.filter fun i => !(M i j)
  have lu : 4 ≤ U.length := by
    have g := EncodeTail.complement T (fun i => M i j)
    change row (transpose M) T j ≤ 5 at lo
    rw [count_bit] at lo
    change (T.filter (fun i => M i j)).length ≤ 5 at lo
    change U.length + _ = _ at g
    omega
  let V := U.take 4
  have nv : V.Nodup := (List.take_sublist _ _).nodup (List.filter_sublist.nodup n)
  have lv : V.length = 4 := List.length_take_of_le lu
  have sv : V ⊆ T := fun _ hi => (List.mem_filter.mp (List.mem_of_mem_take hi)).1
  have bv : PairBound M V C := fun x hx y hy => pb x (s (sv hx)) y (s (sv hy))
  have zv : col M V j = 0 := by
    unfold col
    rw [congr_total (g:=fun _ => 0) ?_,tot_const,Nat.mul_zero]
    intro i hi
    have ne : (!(M i j)) = true := (List.mem_filter.mp (List.mem_of_mem_take hi)).2
    simp at ne
    simp [bit,ne]
  have massV : total C (col M V) = 20 := by
    rw [← mass,congr_total (g:=fun _ => 5) (fun i hi => w i (sv hi)),tot_const,lv]
  have imp := missing_column_bound nv bv j hj zv 5 6 quadraticSmall
  rw [massV,lv,lc] at imp
  omega

theorem quad10 (d : Nat) : 10*d ≤ d*d + 25 := by
  by_cases h : 5 ≤ d
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl <;> decide

/-- With a six-row present, every five-row uses both of the remaining
columns. Bound the five-rows by applying different quadratic estimates
on the six columns and their complement. -/
theorem fives_with_six (nr : R.Nodup) (lc : C.length = 8) (pb : PairBound M R C)
    {x : I} (hx : x ∈ R) (six : row M C x = 6) :
    (R.filter fun i => row M C i == 5).length ≤ 4 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨T,n,l,s,w⟩ := take_wts M R C nr 5 5 big
  have wt : total C (col M T) = 25 := by
    rw [← mass,congr_total (g:=fun _ => 5) w,tot_const,l]
  have sq := square_bound n (show PairBound M T C from
    fun i hi j hj => pb i (s hi) j (s hj))
  rw [wt,l] at sq
  have top : total C (fun j => bit M x j * col M T j) ≤ 15 := by
    have b := upper (s:=T) (f:=meet M C x) (g:=fun _ => 3)
      (fun i hi => pb x hx i (s hi) (by rintro rfl; have := w x hi; omega))
    rw [tot_const,l] at b
    unfold meet at b
    rw [exchange T C (fun i j => bit M x j * bit M i j)] at b
    simp only [tot_mul] at b
    exact b
  have oncol (j : I) (_ : j ∈ C) :
      10 * col M T j + 19 * bit M x j ≤
      col M T j * col M T j + 25 + 5 * (bit M x j * col M T j) := by
    cases m : M x j
    · simpa [bit,m] using quad10 (col M T j)
    · simp [bit,m]
      have := quadraticSmall (col M T j)
      omega
  have z := upper (s:=C) (f:=fun j => 10 * col M T j + 19 * bit M x j)
    (g:=fun j => col M T j * col M T j + 25 + 5 * (bit M x j * col M T j)) oncol
  unfold row at six
  rw [tot_add,tot_mul,tot_mul,wt,six,tot_add,tot_add,tot_const,lc,tot_mul] at z
  omega

theorem sixes_eight (nr : R.Nodup) (lc : C.length = 8) (pb : PairBound M R C) :
    (R.filter fun i => row M C i == 6).length ≤ 1 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨T,n,l,s,w⟩ := take_wts M R C nr 6 2 big
  have sq := square_bound n (show PairBound M T C from
    fun i hi j hj => pb i (s hi) j (s hj))
  have wt : total C (col M T) = 12 := by
    rw [← mass,congr_total (g:=fun _ => 6) w,tot_const,l]
  have z := upper (s:=C) (f:=fun j => 3 * col M T j)
    (g:=fun j => col M T j * col M T j + 2) (fun _ _ => quad3 _)
  rw [tot_mul,wt,tot_add,tot_const,lc] at z
  rw [wt,l] at sq
  omega

theorem Shared.four_base (h : Shared M a b C) :
    total (others a b) (row M C) ≤ 52 +
      ((others a b).filter fun i => row M C i == 5).length +
      2 * ((others a b).filter fun i => row M C i == 6).length := by
  have s := upper (s := others a b) (f := row M C)
    (g := fun x => 4 + (if row M C x == 5 then 1 else 0) + 2 * (if row M C x == 6 then 1 else 0))
    (fun x hx => by
      have := h.six hx
      simp only [beq_iff_eq]
      split <;> split <;> omega)
  rw [tot_add,tot_add,tot_const,lengthOthers h.ab,filter_count,tot_mul,filter_count] at s
  exact s

theorem Shared.eight_six (h : Shared M a b C) (lc : C.length = 8)
    {x : I} (hx : x ∈ others a b) (six : row M C x = 6) :
    total C (col M allLines) ≤ 74 := by
  have z := fives_with_six (nodupOthers a b) lc h.pairs hx six
  have s := sixes_eight (nodupOthers a b) lc h.pairs
  have w := h.four_base
  rw [h.balance,lc]
  omega

theorem Shared.eight (h : Shared M a b C) (lc : C.length = 8) :
    total C (col M allLines) ≤ 76 := by
  by_cases has : ∃ x ∈ others a b, row M C x = 6
  · obtain ⟨x,hx,six⟩ := has
    exact Nat.le_trans (h.eight_six lc hx six) (by decide)
  have z : ((others a b).filter fun i => row M C i == 6) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨m,e⟩ := List.mem_filter.mp hx
    exact has ⟨x,m,beq_iff_eq.mp e⟩
  have f := fives_eight (nodupOthers a b) lc h.pairs
  have w := h.four_base
  rw [z,List.length_nil] at w
  rw [h.balance,lc]
  omega

end Ten
#print axioms Ten.Shared.ten
#print axioms Ten.Shared.nine
#print axioms Ten.Shared.eight
#print axioms Ten.Shared.eight_six
#print axioms Ten.high_shared
#print axioms Ten.high_shared_col
