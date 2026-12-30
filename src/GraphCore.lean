module
public import Raw
@[expose] public section


/-! Reconstruct rows using a reducible insertion sort. If the restored
word is a genuine marked path, column saturation forces every graph
degree sum to be four or five, independently of the special mask. -/
namespace Review73
open Phase72 Phase73 Z15Review71 Phase72.DM

theorem ins_sound (x : Nat) (L : List Nat) :
    (ins x L).Perm (x :: L) := by
  induction L with
  | nil => exact .refl _
  | cons y L ih =>
    rw [ins]
    split
    · exact .refl _
    · exact (ih.cons y).trans (List.Perm.swap x y L)

theorem ins_sorted (x : Nat) (L : List Nat) (h : L.Pairwise (· ≤ ·)) :
    (ins x L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [ins]
  | cons y L ih =>
    obtain ⟨low,sorted⟩ := List.pairwise_cons.mp h
    rw [ins]
    split
    · next le =>
        apply List.pairwise_cons.mpr
        refine ⟨?_,h⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl|mem
        · exact le
        · exact Nat.le_trans le (low m mem)
    · next gt =>
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih sorted⟩
        intro m hm
        rcases List.mem_cons.mp ((ins_sound x L).subset hm) with rfl|mem
        · omega
        · exact low m mem

theorem isort_eq (L : List Nat) :
    isort L = L.mergeSort (fun i j => decide (i ≤ j)) := by
  have basic (W : List Nat) : (isort W).Perm W ∧ (isort W).Pairwise (· ≤ ·) := by
    induction W with
    | nil => exact ⟨.refl _,.nil⟩
    | cons x W ih =>
      exact ⟨(ins_sound _ _).trans (ih.1.cons _),ins_sorted x _ ih.2⟩
  let cmp := fun i j : Nat => decide (i ≤ j)
  have tr : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have tot : ∀ i j, (cmp i j || cmp j i) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total
  have sorted : (L.mergeSort cmp).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort tr tot L).imp (fun q => of_decide_eq_true q)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (basic L).2 sorted ((basic L).1.trans (List.mergeSort_perm L cmp).symm)

theorem enter_path (T : List Nat) (g : GraphCounts T)
    (a : Nat) (B C : List Nat) (eq : restore a B C = T) :
    enter a B C = [3 :: 5 :: T] := by
  let A := [25,41,a]
  let D := 50::B
  let s := recover A D C
  let V := A ++ D ++ C ++ [s]
  have perm : T.Perm V := by
    rw [← eq]
    exact List.mergeSort_perm V _
  have degree (j : Nat) (lo : 3 ≤ j) (hi : j < 8) : dOK (sumRows A D C j) = true := by
    have sup := g.cap j hi
    have p : countCol T j = countCol V j := (perm.filter _).length_eq
    have z (w : Nat) (lw : w < 8) : bit w j = 0 := by
      unfold bit
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show w < 2^3 from lw)
        (Nat.pow_le_pow_right (by decide) lo))]
      rfl
    rw [countCol_sum,sm_cons,sm_cons,z 3 (by decide),z 5 (by decide),Nat.zero_add,
      Nat.zero_add,← countCol_sum,p] at sup
    unfold V at sup
    rw [countCol_sum,sm_append,sm_append,sm_append,← countCol_sum,← countCol_sum,
      ← countCol_sum,sm_cons,show sm [] (fun m => bit m j) = 0 by rfl,Nat.add_zero] at sup
    change sumRows A D C j + bit s j = 5 at sup
    simp only [dOK,Bool.and_eq_true,decide_eq_true_eq]
    unfold bit at sup
    split at sup <;> omega
  have sorted : isort V = T := by rw [isort_eq]; exact eq
  change (if dOK (sumRows A D C 3) && dOK (sumRows A D C 4) &&
     dOK (sumRows A D C 5) && dOK (sumRows A D C 6) && dOK (sumRows A D C 7)
      then [3 :: 5 :: isort V] else []) = [3 :: 5 :: T]
  simp only [degree 3 (by decide) (by decide),degree 4 (by decide) (by decide),
    degree 5 (by decide) (by decide),degree 6 (by decide) (by decide),
    degree 7 (by decide) (by decide),sorted]
  rfl

theorem path_select (U : List Nat)
    (h : go (fun L => decide (L = 3::5::25::41::50::U)) 14 [] rowPool 40 = true) :
    ∃ a ∈ poolA, 3::5::25::41::50::U ∈ selected a := by
  obtain ⟨a,ha,B,hB,C,hC,eq⟩ := graph4900 U h
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨B,hB,List.mem_flatMap.mpr ⟨C,hC,?_⟩⟩⟩
  rw [enter_path _ (graph_counts _ h) _ _ _ eq]
  exact List.mem_cons_self

end Review73
#print axioms Review73.path_select
