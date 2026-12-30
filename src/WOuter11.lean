module
public import WChecks
public import WOuter
@[expose] public section


/-!
When the eleven columns exhaust the pivot's support, there are four
external columns. Sort their actual indices by their residual degrees.
Each supported degree pattern is verified from the sum with repetitions.
-/
namespace Nine.Wide
open Z15 Deletion Digits EncodeTail TailSuffices
variable {M : Mat} {a : I} {R C : List I}

theorem degrees (k : Nat) (W : List Nat) (len : W.length = 4)
    (bounds : ∀ d ∈ W, 9 ≤ d ∧ d ≤ 13) (s : 19 + W.sum = k)
    (wt : k = 60 ∨ k = 59) : ∃ V, W.Perm V ∧ V ∈ patterns k := by
  let geq := fun a b : Nat => decide (a ≥ b)
  have p := List.mergeSort_perm W geq
  have ord := List.pairwise_mergeSort (le := geq)
    (by intro a b c; simp only [geq, decide_eq_true_eq]; omega)
    (by intro a b; simp only [geq,Bool.or_eq_true,decide_eq_true_eq]; omega) W
  obtain ⟨a,b,c,d,eq⟩ := fourItems (p.length_eq.trans len)
  rw [eq] at p ord
  have a13 := (bounds a (p.mem_iff.mp (by simp))).2
  have d9 := (bounds d (p.mem_iff.mp (by simp))).1
  rw [← permNat_sum p] at s
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at s
  simp [geq,List.pairwise_cons] at ord
  refine ⟨[a,b,c,d],p.symm,?_⟩
  rcases wt with rfl | rfl
  · simp [patterns]
    by_cases a3 : a=13
    · left; omega
    by_cases a2 : a=12
    · by_cases b1 : b=11
      · right; left; omega
      · right; right; left; omega
    by_cases b1 : b=11
    · right; right; right; left; omega
    · right; right; right; right; omega
  · simp [patterns]
    by_cases a3 : a=13
    · left; omega
    by_cases a2 : a=12
    · right; left; omega
    by_cases b1 : b=11
    · right; right; left; omega
    by_cases a1 : a=11
    · right; right; right; left; omega
    · right; right; right; right; omega

theorem inside_bal (h : Regular M 12 13) (hi : row M allLines a = 11) :
    total (rest a) (row M (inside M a)) + total (outside M a) (col M allLines) = 135 := by
  have w := h.1.2
  unfold weight at w
  rw [mass] at w
  have split : total (inside M a) (col M allLines) + total (outside M a) (col M allLines)
      = total allLines (col M allLines) := partition allLines (M a) (col M allLines)
  have eq := congr_total (L := inside M a)
    (f := col M allLines) (g := fun j => 1 + col M (rest a) j) (inside_incidence M a)
  have len : (inside M a).length = 11 := (count_bit M allLines a).symm.trans hi
  rw [tot_add,tot_const,len,← mass M (rest a) (inside M a)] at eq
  omega

theorem safe_masks {M : Mat} {a : I} (reg : Regular M 12 13)
    (R C E : List I) (pr : R.Perm (rest a)) (pq : C.Perm (inside M a))
    (pe : E.Perm (outside M a)) :
    Good ((E ++ C).map (support M R)) := by
  have ne : E.Nodup := pe.symm.nodup (List.filter_sublist.nodup nodupAll)
  have nc : C.Nodup := pq.symm.nodup (List.filter_sublist.nodup nodupAll)
  have both : (E ++ C).Nodup := List.nodup_append.mpr ⟨ne,nc,by
    intro i hi j hj eq
    subst j
    have z := (mem_out M a i).mp (pe.mem_iff.mp hi)
    have m := (List.mem_filter.mp (pq.mem_iff.mp hj)).2
    exact Bool.noConfusion (z.symm.trans m)⟩
  have lr : R.length = 14 := pr.length_eq.trans
    (by rw [rest,List.length_erase_of_mem (memAll a),allLines,List.length_finRange])
  intro t ht
  obtain ⟨x,_,y,_,z,_,j,_,xy,xz,xj,yz,yj,zj,rfl⟩ := CloseTail.quad_in both t ht
  have claim := TenOutside.four_rest reg.1.1 a x y z j xy xz xj yz yj zj
  unfold support
  rw [and_digits,and_digits,and_digits]
  apply CloseTail.digit_test (a := a) pr lr
  simpa only [Bool.and_assoc] using claim

theorem outer11 (h : Regular M 12 13) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true) (ha : row M allLines a = 11)
    (wt : cost (encode M R C) = 60 ∨ cost (encode M R C) = 59) :
    ∃ X : List Nat, (∀ x ∈ X, x < 16384) ∧
      (X.map ClearBits.pop) ∈ patterns (cost (encode M R C)) ∧
      TailSuffices.Good (X ++ columns (encode M R C)) := by
  have pq : C.Perm (inside M a) := by
    obtain ⟨B,p⟩ := remaining (inside M a) C nc
      (fun j hj => List.mem_filter.mpr ⟨memAll _,occ _ hj⟩)
    have eq := p.length_eq
    have il : (inside M a).length = 11 := (count_bit M allLines a).symm.trans ha
    rw [List.length_append,il,lc] at eq
    rw [List.eq_nil_of_length_eq_zero (show B.length=0 by omega),List.append_nil] at p
    exact p
  have lr : R.length = 14 := pr.length_eq.trans (lenErase a)
  have sum : 19 + ((outside M a).map (col M allLines)).sum = cost (encode M R C) := by
    have z := Nine.transfer_sum M a R C pq lc
    have rr : total R (row M (inside M a)) = total (rest a) (row M (inside M a)) :=
      (pr.map _).sum_nat
    rw [lr,rr] at z
    have eq := inside_bal h ha
    change 19 + total (outside M a) (col M allLines) = _
    omega
  obtain ⟨W,perm,precise⟩ := degrees _ ((outside M a).map (col M allLines))
    (by rw [List.length_map]; exact out_four M a ha) (by
      intro d hd
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
      exact ⟨h.2.1.2 j,h.2.2.2.2 j⟩) sum wt
  obtain ⟨E,pe,ew⟩ := lift_degrees _ perm
  refine ⟨E.map (support M R),?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact CloseTail.short_digits R _ lr
  · rw [←ew] at precise
    rw [List.map_map]
    have eq : E.map (ClearBits.pop ∘ support M R) = E.map (col M allLines) := by
      apply List.map_congr_left
      intro j hj
      have out := (mem_out M a j).mp (pe.mem_iff.mp hj)
      have s : col M allLines j = bit M a j + col M (rest a) j := peel (memAll a) _
      rw [show bit M a j = 0 from by simp [bit,out],Nat.zero_add] at s
      exact (support_pop M a R pr j).trans s.symm
    rw [eq]
    exact precise
  · rw [cols_encode M R C lc,←List.map_append]
    exact safe_masks h R C E pr pq pe

end Nine.Wide
#print axioms Nine.Wide.outer11
