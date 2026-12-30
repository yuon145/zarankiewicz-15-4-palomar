module
public import PShared
public import NineWeights
public import NineOut
@[expose] public section


/-!
Signature B, and a slightly stronger local obstruction. Only the common
rows of the two marked columns need a mass lower bound. The marked
lines themselves may have arbitrary degrees.
-/
namespace Ten.SignatureB
open Z15 Deletion Nine

variable {M : Mat} {a b z w : I} {C S : List I}

/-- Six chosen residual rows carry at least 28 ones if the residual
    mass is at least 64. All but at most one row have weight at most 5. -/
theorem six_lower (h : Shared M a b C) (lc : C.length = 9)
    (massC : 82 ≤ total C (col M allLines))
    (nd : S.Nodup) (ls : S.length = 6) (sub : S ⊆ others a b) :
    28 ≤ total S (row M C) := by
  have hi : ∃ j ∈ C, 9 < col M allLines j := by
    apply Classical.byContradiction
    intro no
    have u := upper (s:=C) (f:=col M allLines) (g:=fun _ => 9)
      (fun j hj => Nat.le_of_not_gt fun p => no ⟨j,hj,p⟩)
    rw [tot_const,lc] at u
    omega
  obtain ⟨j,hj,high⟩ := hi
  have few : ((others a b).filter fun i => row M C i == 6).length ≤ 1 := by
    apply Nat.le_of_not_gt
    intro many
    obtain ⟨T,n,l,p,z,t⟩ := h.sixes_avoid hj high 2 many
    have bound := missing_column_bound n p j hj z 3 2 quad3
    rw [t,l,lc] at bound
    omega
  let membership := fun i => decide (i ∈ S)
  have perm : ((others a b).filter membership).Perm S := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (nodupOthers a b)) nd).mpr
    intro i
    exact ⟨fun q => of_decide_eq_true (List.mem_filter.mp q).2,
      fun m => List.mem_filter.mpr ⟨sub m,decide_eq_true m⟩⟩
  have l : ((others a b).filter membership).length = 6 := perm.length_eq.trans ls
  have step := upper (s := others a b)
    (f := fun i => row M C i + 5 * if membership i then 1 else 0)
    (g := fun i => 5 + (if row M C i == 6 then 1 else 0) +
        (if membership i then row M C i else 0))
    (fun i hi => by
      have := h.six hi
      simp only [beq_iff_eq]
      split <;> split <;> omega)
  rw [tot_add,tot_mul,filter_count,l,tot_add,tot_add,tot_const,lengthOthers h.ab,
    filter_count] at step
  rw [h.balance,lc] at massC
  have eq : total (others a b) (fun i => if membership i then row M C i else 0) =
      total S (row M C) := by
    have id : ∀ R : List I, total R (fun i => if membership i then row M C i else 0) =
        total (R.filter membership) (row M C) := by
      intro R
      induction R with
      | nil => rfl
      | cons x xs ih =>
        cases e : membership x <;> simp [List.filter,tot_cons,e,ih]
    rw [id]
    exact permNat_sum (perm.map (row M C))
  omega

/-- A weight-six row outside the opposite nine-row block would give
    six columns carrying at most 27 ones there. -/
theorem low_outside (safe : NoFour M) (minR : ColumnMin9 (transpose M))
    (minC : ColumnMin9 M) (ab : a ≠ b) (zw : z ≠ w)
    (az : M a z = false) (aw : M a w = false) (bz : M b z = false)
    (lr : (common (transpose M) z w).length = 9)
    (massR : 82 ≤ total (common (transpose M) z w) (row M allLines))
    {x : I} (hx : x ∈ others a b)
    (out : x ∉ common (transpose M) z w) :
    row M (common M a b) x ≤ 5 := by
  let R := common (transpose M) z w
  let T := tripleCols M a b x
  have rows : R ⊆ others a b := by
    intro i hi
    have m : M i z = true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hi).2).1
    exact memOthers.mpr ⟨fun eq => Bool.noConfusion ((eq ▸ m : M a z = true).symm.trans az),
      fun eq => Bool.noConfusion ((eq ▸ m : M b z = true).symm.trans bz)⟩
  have cols : T ⊆ others z w := by
    intro j hj
    have m : M a j = true := ((Bool.and_eq_true _ _).mp
        (List.mem_filter.mp (List.mem_filter.mp hj).1).2).1
    exact memOthers.mpr ⟨fun eq => Bool.noConfusion ((eq ▸ m : M a z = true).symm.trans az),
      fun eq => Bool.noConfusion ((eq ▸ m : M a w = true).symm.trans aw)⟩
  have hs : Shared (transpose M) z w R :=
    ⟨safe_transpose M safe,minR,zw,List.filter_sublist.nodup nodupAll,fun _ i => i⟩
  obtain ⟨xa,xb⟩ := memOthers.mp hx
  have cap := triple_at_most_six M safe minC a b x ab xa xb
  apply Nat.le_of_not_gt
  intro big
  rw [count_bit] at big
  have len : T.length = 6 := Nat.le_antisymm cap big
  have nd : T.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  have low : 28 ≤ total T (col M R) := six_lower hs lr massR nd len cols
  have high := upper (s:=R) (f:=row M T) (g:=fun _ => 3) (by
    intro i hi
    have ne : x ≠ i := fun e => out (e.symm ▸ hi)
    unfold T tripleCols
    rw [filter_row]
    exact (pair_residual safe ab) x hx i (rows hi) ne)
  change R.length = 9 at lr
  rw [tot_const,lr,mass] at high
  omega

/-- A local obstruction implied by the second signature. -/
theorem no_frame (safe : NoFour M) (minR : ColumnMin9 (transpose M))
    (minC : ColumnMin9 M) (ab : a ≠ b) (zw : z ≠ w)
    (az : M a z = false) (aw : M a w = false) (bz : M b z = false)
    (lc : (common M a b).length = 9) (lr : (common (transpose M) z w).length = 9)
    (massR : 82 ≤ total (common (transpose M) z w) (row M allLines))
    (other : ∀ i ∈ others a b, i ∉ common (transpose M) z w → 10 ≤ row M allLines i) :
    False := by
  let p := fun j => M a j && M b j
  let q := fun i => M i z && M i w
  let P := (others a b).filter fun i => !(q i)
  let Q := (others z w).filter fun j => !(p j)
  have pz : p z = false := by simp [p,az]
  have pw : p w = false := by simp [p,aw]
  have qa : q a = false := by simp [q,az]
  have qb : q b = false := by simp [q,bz]
  have nP : P.Nodup := List.filter_sublist.nodup (nodupOthers a b)
  have nQ : Q.Nodup := List.filter_sublist.nodup (nodupOthers z w)
  have lP : P.length = 4 := filter_outside ab q qa qb lr
  have lQ : Q.length = 4 := filter_outside zw p pz pw lc
  apply (noFour_iff_rect M).mp safe
  refine ⟨P,Q,nP,nQ,lP,lQ,?_⟩
  intro i hi
  obtain ⟨hi,miss⟩ := List.mem_filter.mp hi
  have avoid : ¬ (M i z = true ∧ M i w = true) := by
    rintro ⟨e,d⟩
    simp [q,e,d] at miss
  have no : i ∉ common (transpose M) z w := by
    intro use
    exact avoid ((Bool.and_eq_true _ _).mp (List.mem_filter.mp use).2)
  have high := other i hi no
  have ord := low_outside safe minR minC ab zw az aw bz lr massR hi no
  have lower : 5 ≤ row M (common M a b) i := by
    have step := upper (s:=allLines)
      (f:=fun j => bit M i j + (if p j then 1 else 0) + (if j = z then 1 else 0)
        + (if j = w then 1 else 0))
      (g:=fun j => 1 + (if p j then bit M i j else 0) +
        (if j = z then bit M i z else 0) + (if j = w then bit M i w else 0))
      (by
        intro j _
        by_cases jz : j = z
        · subst j; simp [pz,zw]; omega
        by_cases jw : j = w
        · subst j; simp [pw,zw.symm]; omega
        simp [jz,jw,bit]
        split <;> split <;> omega)
    have leaner (f : I → Nat) (k : I) :
        total allLines (fun j => if j = k then f k else 0) = f k := by
      rw [peel (memAll k),congr_total (g:=fun _ => 0) ?_,tot_const]
      · simp
      · intro j hj
        simp [(nodupAll.mem_erase_iff.mp hj).1]
    have filt : ∀ T : List I,
        total T (fun j => if p j then bit M i j else 0) = row M (T.filter p) i := by
      intro T
      unfold row
      induction T with
      | nil => rfl
      | cons x xs ih => cases e : p x <;> simp [List.filter,tot_cons,e,ih]
    have hit : bit M i z + bit M i w ≤ 1 := by
      cases e : M i z <;> cases d : M i w <;> simp [bit,e,d] at * <;> contradiction
    rw [tot_add,tot_add,tot_add,filter_count,leaner (fun _ => 1) z,leaner (fun _ => 1) w,
        tot_add,tot_add,tot_add,tot_const,filt,leaner (bit M i) z,leaner (bit M i) w,
        show allLines.length = 15 from List.length_finRange] at step
    change row M allLines i + (common M a b).length + 1 + 1 ≤
      15 * 1 + row M (common M a b) i + bit M i z + bit M i w at step
    omega
  exact outside_full zw p pz pw lc high (Nat.le_antisymm ord lower) avoid

end Ten.SignatureB
#print axioms Ten.SignatureB.no_frame

namespace Ten.SignatureB
open Z15 Deletion Nine

theorem mass82 {M : Mat} {a b z w : I} (h : Regular M 12 13) (cap : Cap M 12)
    (ab : a ≠ b) (az : M a z = false) (bz : M b z = false)
    (lr : (common (transpose M) z w).length = 9)
    (other : ∀ i, i ≠ a → i ≠ b → row M allLines i ≤ 10) :
    82 ≤ total (common (transpose M) z w) (row M allLines) := by
  let p := fun i => M i z && M i w
  let R := allLines.filter p
  let P := allLines.filter (fun i => !(p i))
  have lR : R.length = 9 := lr
  have lP : P.length = 6 := by
    have t := partition allLines p (fun _ => 1)
    rw [tot_const,tot_const,tot_const,show allLines.length = 15 from List.length_finRange] at t
    change R.length * 1 + P.length * 1 = _ at t
    omega
  have pa : a ∈ P := by simp [P,p,memAll,az]
  have pb : b ∈ P.erase a := (List.mem_erase_of_ne ab.symm).mpr (by simp [P,p,memAll,bz])
  have nd : P.Nodup := List.filter_sublist.nodup nodupAll
  have bound := upper (s := (P.erase a).erase b) (f := row M allLines)
    (g := fun _ => 10) (fun i hi =>
      other i (nd.mem_erase_iff.mp (List.mem_of_mem_erase hi)).1
        ((nd.erase a).mem_erase_iff.mp hi).1)
  rw [tot_const,List.length_erase_of_mem pb,List.length_erase_of_mem pa,lP] at bound
  have sum : total R (row M allLines) + total P (row M allLines) = 146 :=
    (partition allLines p _).trans h.1.2
  rw [peel pa,peel pb] at sum
  have ca := cap.1 a
  have cb := cap.1 b
  change 82 ≤ total R (row M allLines)
  omega

end Ten.SignatureB
#print axioms Ten.SignatureB.mass82
