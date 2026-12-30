module
public import WInner
public import WMatrix
@[expose] public section


/-!
For eleven columns meeting the pivot a, choose a twelfth occupied
column e. The three remaining columns need not all miss the pivot.
At residual weights 94 and 8 the three collectively meet at least
31 of the 42 remaining positions. Some two of their 14-bit supports
have intersection of size at least seven. Four-column safety applies
to this pair and any two of the twelve already selected columns.
-/
namespace Nine.Wide
open Z15 Deletion EncodeTail Digits

def PairSafe (y : Nat) (C : List Nat) : Prop :=
  ∀ i j : Nat, i < j → j < C.length →
    ClearBits.pop (y &&& (C[i]! &&& C[j]!)) ≤ 3

variable {M : Mat} {a e f g : I} {R C : List I}

theorem pairSafe_map (safe : NoFour M) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (fg : f ≠ g) (nf : f ∉ C) (ng : g ∉ C) :
    PairSafe (support M R f &&& support M R g) (C.map (support M R)) := by
  intro i j ij lim
  have hi : i < C.length := by rw [List.length_map] at lim; omega
  have hj : j < C.length := by simpa using lim
  have fi : f ≠ C[i] := fun q => nf (q.symm ▸ List.getElem_mem hi)
  have fj : f ≠ C[j] := fun q => nf (q.symm ▸ List.getElem_mem hj)
  have gi : g ≠ C[i] := fun q => ng (q.symm ▸ List.getElem_mem hi)
  have gj : g ≠ C[j] := fun q => ng (q.symm ▸ List.getElem_mem hj)
  have u : C[i] ≠ C[j] := fun q => Nat.ne_of_lt ij (nc.getElem_inj.mp q)
  have cap := (noFour_iff _).mp (safe_transpose M safe)
    f g C[i] C[j] fg fi.symm gi.symm fj.symm gj.symm u
  let p := fun r => (M r f && M r g) && (M r C[i] && M r C[j])
  have sub : (R.filter p) ⊆
      (tripleCols (transpose M) f g C[i]).filter ((transpose M) C[j]) := by
    intro r hr
    rw [inFour]
    have hit := (List.mem_filter.mp hr).2
    simp only [p,Bool.and_eq_true] at hit
    exact ⟨hit.1.1,hit.1.2,hit.2⟩
  have lr : R.length = 14 := pr.length_eq.trans (lenErase a)
  have nr : R.Nodup := pr.symm.nodup (nodupAll.erase _)
  rw [getElem!_pos _ i (by omega),getElem!_pos _ j lim,List.getElem_map,List.getElem_map]
  unfold support
  rw [and_digits,and_digits,and_digits,pop_map _ _ (by omega)]
  exact Nat.le_trans ((List.filter_sublist.nodup nr).length_le_of_subset sub) cap

theorem intersect_seven (M : Mat) (R : List I) (lr : R.length = 14)
    (f g : I) (big : 21 ≤ col M R f + col M R g) :
    7 ≤ ClearBits.pop (support M R f &&& support M R g) := by
  have bound := upper (s:=R) (f:=fun i => bit M i f + bit M i g)
    (g:=fun i => 1 + (if M i f && M i g then 1 else 0))
    (fun i _ => by cases p : M i f <;> cases q : M i g <;> simp [bit,p,q])
  rw [tot_add,tot_add,tot_const,lr,filter_count] at bound
  rw [support,support,and_digits,pop_map _ _ (by omega)]
  unfold col at big
  omega

theorem remaining (L S : List I) (nd : S.Nodup) (sub : S ⊆ L) :
    ∃ B, (S ++ B).Perm L := by
  induction S generalizing L with
  | nil => exact ⟨L,.refl _⟩
  | cons i S ih =>
    obtain ⟨ni,n⟩ := List.nodup_cons.mp nd
    have m : i ∈ L := sub List.mem_cons_self
    have sub' : S ⊆ L.erase i := by
      intro j hj
      have ji : j ≠ i := fun e => ni (e ▸ hj)
      exact (List.mem_erase_of_ne ji).mpr (sub (List.mem_cons_of_mem _ hj))
    obtain ⟨B,p⟩ := ih (L.erase i) n sub'
    exact ⟨B,(p.cons i).trans (List.perm_cons_erase m).symm⟩

theorem two_big {B : List I} (f : I → Nat) (nd : B.Nodup)
    (lb : B.length = 3) (b : 31 ≤ total B f) :
    ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ 21 ≤ f u + f v := by
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, B = [i,j,k] := by
    cases B with
    | nil => simp at lb
    | cons i B =>
      cases B with
      | nil => simp at lb
      | cons j B =>
        cases B with
        | nil => simp at lb
        | cons k B =>
          simp only [List.length_cons] at lb
          exact ⟨i,j,k,by rw [List.eq_nil_of_length_eq_zero (show B.length = 0 by omega)]⟩
  simp only [tot_cons,tot_nil] at b
  have ij : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ik : i ≠ k := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have jk : j ≠ k := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  by_cases u : 21 ≤ f i + f j
  · exact ⟨i,by simp,j,by simp,ij,u⟩
  by_cases v : 21 ≤ f i + f k
  · exact ⟨i,by simp,k,by simp,ik,v⟩
  exact ⟨j,by simp,k,by simp,jk,by omega⟩

theorem occupied_extra (lc : C.length = 11) (ha : 12 ≤ row M allLines a) :
    ∃ e ∉ C, M a e = true := by
  apply Classical.byContradiction
  intro no
  have sub : allLines.filter (M a) ⊆ C := by
    intro i hi
    apply Classical.byContradiction
    exact fun ni => no ⟨i,ni,(List.mem_filter.mp hi).2⟩
  have t := (List.filter_sublist.nodup nodupAll).length_le_of_subset sub
  rw [count_bit] at ha
  omega

theorem support_top (h : Regular M 12 13) (pr : R.Perm (rest a)) (ae : M a e = true) :
    ClearBits.pop (support M R e) ≤ 12 := by
  have top := h.2.2.2.2 e
  rw [inside_incidence M a e (List.mem_filter.mpr ⟨memAll _,ae⟩)] at top
  rw [support_pop M a R pr]
  change col M (rest a) e ≤ 12
  omega

theorem outer_any (h : Regular M 12 13) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true) (ha : 12 ≤ row M allLines a) :
    ∃ x : Nat, x < 16384 ∧ 8 ≤ ClearBits.pop x ∧ ClearBits.pop x ≤ 12 ∧
      Inner x (columns (encode M R C)) := by
  obtain ⟨e,ne,ae⟩ := occupied_extra lc ha
  obtain ⟨lo,bd⟩ := support_range h pr e
  exact ⟨support M R e,bd,lo,support_top h pr ae,inner_one h pr nc lc occ ne ae⟩

theorem outer12 (h : Regular M 12 13) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true) (ha : 12 ≤ row M allLines a)
    (wt : cost (encode M R C) = 60) :
    ∃ x : Nat, x < 16384 ∧ 8 ≤ ClearBits.pop x ∧ ClearBits.pop x ≤ 12 ∧
      Inner x (columns (encode M R C)) ∧
      (ClearBits.pop x = 8 → ∃ z : Nat, z < 16384 ∧ 7 ≤ ClearBits.pop z ∧
        PairSafe z (x :: columns (encode M R C))) := by
  obtain ⟨e,ne,ae⟩ := occupied_extra lc ha
  obtain ⟨lo,bd⟩ := support_range h pr e
  refine ⟨support M R e,bd,lo,support_top h pr ae,inner_one h pr nc lc occ ne ae,?_⟩
  intro eight
  have n := List.nodup_cons.mpr ⟨ne,nc⟩
  obtain ⟨B,p⟩ := remaining allLines _ n (fun i _ => memAll i)
  have lb : B.length = 3 := by
    have len := p.length_eq
    rw [List.length_append,List.length_cons,lc,allLines,List.length_finRange] at len
    omega
  obtain ⟨_,nb,disj⟩ := List.nodup_append.mp (p.symm.nodup nodupAll)
  have lr : R.length = 14 := pr.length_eq.trans (lenErase a)
  have massC := transfer_sum M R C lc
  rw [wt,lr,mass] at massC
  have sum : row M allLines a + total R (row M allLines) = 146 := by
    have t := h.1.2
    unfold weight at t
    rw [peel (memAll a)] at t
    rw [← t]
    exact congrArg (row M allLines a + ·) (pr.map _).sum_nat
  rw [mass] at sum
  have whole : total ((e::C) ++ B) (col M R) = total allLines (col M R) :=
    (p.map _).sum_nat
  rw [← whole] at sum
  have ex : total ((e::C) ++ B) (col M R) =
      col M R e + total C (col M R) + total B (col M R) := by
    unfold total
    rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  rw [ex] at sum
  have ce : col M R e = 8 := by
    rw [support_pop M a R pr] at eight
    exact (pr.map (fun i => bit M i e)).sum_nat.trans eight
  have ha' := h.2.2.2.1 a
  obtain ⟨f,mf,g,mg,fg,big⟩ := two_big (col M R) nb lb (by omega)
  have nf : f ∉ e::C := fun m => disj f m f mf rfl
  have ng : g ∉ e::C := fun m => disj g m g mg rfl
  refine ⟨support M R f &&& support M R g,?_,intersect_seven M R lr f g big,?_⟩
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (support_range h pr f).2
  · rw [cols_encode _ _ _ lc,← List.map_cons]
    exact pairSafe_map h.1.1 pr n fg nf ng

end Nine.Wide
#print axioms Nine.Wide.outer_any
#print axioms Nine.Wide.outer12
