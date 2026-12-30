module
public import NineOuter
@[expose] public section


/-! Distinct column indices in the support test come from the original
matrix. No distinctness of their encoded masks is needed. A pivot meeting
all four columns leaves room for at most two other common rows. -/
namespace Nine.Wide
open Z15 Deletion EncodeTail Digits

def Inner (x : Nat) (D : List Nat) : Prop :=
  ∀ i j k : Nat, i < j → j < k → k < D.length →
    ClearBits.pop (x &&& (D[i]! &&& (D[j]! &&& D[k]!))) ≤ 2

variable {M : Mat} {a e f : I} {R C : List I}

theorem inner_map (safe : NoFour M) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (occ : ∀ j ∈ C, M a j = true) (ne : e ∉ C) (ae : M a e = true) :
    Inner (support M R e) (C.map (support M R)) := by
  intro i j k ij jk lim
  have hi : i < C.length := by rw [List.length_map] at lim; omega
  have hj : j < C.length := by rw [List.length_map] at lim; omega
  have hk : k < C.length := by simpa using lim
  have ei : e ≠ C[i] := fun q => ne (q.symm ▸ List.getElem_mem hi)
  have ej : e ≠ C[j] := fun q => ne (q.symm ▸ List.getElem_mem hj)
  have ek : e ≠ C[k] := fun q => ne (q.symm ▸ List.getElem_mem hk)
  have u : C[i] ≠ C[j] := fun q => Nat.ne_of_lt ij (nc.getElem_inj.mp q)
  have v : C[j] ≠ C[k] := fun q => Nat.ne_of_lt jk (nc.getElem_inj.mp q)
  have w : C[i] ≠ C[k] := fun q => Nat.ne_of_lt (Nat.lt_trans ij jk) (nc.getElem_inj.mp q)
  have cap := (noFour_iff _).mp (safe_transpose M safe)
    e C[i] C[j] C[k] ei ej.symm u.symm ek.symm w.symm v
  let p := fun r => M r e && (M r C[i] && (M r C[j] && M r C[k]))
  have sub : a :: ((rest a).filter p) ⊆
      (tripleCols (transpose M) e C[i] C[j]).filter ((transpose M) C[k]) := by
    intro r hr
    rw [inFour]
    rcases List.mem_cons.mp hr with rfl|m
    · exact ⟨ae,occ _ (List.getElem_mem hi),occ _ (List.getElem_mem hj),
        occ _ (List.getElem_mem hk)⟩
    · have hit := (List.mem_filter.mp m).2
      simp only [p,Bool.and_eq_true] at hit
      exact hit
  have nd : (a :: ((rest a).filter p)).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun ha => (nodupAll.mem_erase_iff.mp (List.mem_filter.mp ha).1).1 rfl,
      List.filter_sublist.nodup (nodupAll.erase a)⟩
  have size := Nat.le_trans (nd.length_le_of_subset sub) cap
  rw [List.length_cons] at size
  have lr : R.length = 14 := pr.length_eq.trans (lenErase a)
  rw [getElem!_pos _ i (by omega),getElem!_pos _ j (by omega),getElem!_pos _ k lim,
    List.getElem_map,List.getElem_map,List.getElem_map]
  unfold support
  rw [and_digits,and_digits,and_digits,pop_map _ _ (by omega),(pr.filter p).length_eq]
  omega

theorem support_range (h : Regular M 12 13) (pr : R.Perm (rest a)) (e : I) :
    8 ≤ ClearBits.pop (support M R e) ∧ support M R e < 16384 := by
  constructor
  · have lo := h.2.1.2 e
    have eq := lost (M:=M) (memAll a) e
    rw [support_pop M a R pr]
    unfold TenPivot.rest
    omega
  · have lr : R.length = 14 := pr.length_eq.trans (lenErase a)
    have b := Digits.bound (R.map fun r => M r e)
    rw [List.length_map,lr] at b
    exact b

theorem inner_one (h : Regular M 12 13) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true) (ne : e ∉ C) (ae : M a e = true) :
    Inner (support M R e) (columns (encode M R C)) := by
  rw [cols_encode M R C lc]
  exact inner_map h.1.1 pr nc occ ne ae

theorem inner_two (h : Regular M 12 13) (pr : R.Perm (rest a)) (nc : C.Nodup)
    (lc : C.length = 11) (occ : ∀ j ∈ C, M a j = true) (ne : e ∉ C) (ae : M a e = true)
    (nf : f ∉ C) (af : M a f = true) (ef : e ≠ f) :
    Inner (support M R e) (support M R f :: columns (encode M R C)) := by
  rw [cols_encode M R C lc,← List.map_cons]
  apply inner_map h.1.1 pr (List.nodup_cons.mpr ⟨nf,nc⟩) _ _ ae
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact af
    · exact occ j m
  · exact fun m => (List.mem_cons.mp m).elim ef ne

end Nine.Wide
#print axioms Nine.Wide.inner_one
#print axioms Nine.Wide.inner_two
#print axioms Nine.Wide.support_range
