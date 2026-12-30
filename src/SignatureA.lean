module
public import SignatureB
public import ADerive
@[expose] public section

/-!
The repeated omission from signature A yields the same two overlapping
nine-line neighbourhoods used by signature B. No search over blocks is needed.
-/
namespace Ten.SignatureA
open Z15 Deletion Nine

theorem common9 {M : Mat} (h : Regular M 12 13) {a b u v : I}
    (ab : a ≠ b) (uv : u ≠ v)
    (au : M a u = false) (av : M a v = false)
    (bu : M b u = false) (bv : M b v = false)
    (sum : 22 ≤ row M allLines a + row M allLines b) :
    (common M a b).length = 9 := by
  let f := fun j => bit M a j + bit M b j
  let g := fun j => 1 + bit M a j * bit M b j
  have le := upper (s:=others u v) (f:=f) (g:=g)
    (fun j _ => by cases i : M a j <;> cases k : M b j <;> simp [f,g,bit,i,k])
  have full : 22 ≤ total allLines f := by
    unfold f
    rw [tot_add]
    exact sum
  have gsum : total allLines g = 15 + (common M a b).length := by
    unfold g
    rw [tot_add,tot_const,show allLines.length = 15 from List.length_finRange]
    change 15 * 1 + meet M allLines a b = _
    rw [← filter_row,count_bit]
    change 15 * 1 + ((inside M a).filter _).length = _
    rw [pair_inside]
  rw [total_remove_pivots uv,show f u = 0 by simp [f,bit,au,bu],
    show f v = 0 by simp [f,bit,av,bv]] at full
  rw [total_remove_pivots uv,show g u = 1 by simp [g,bit,au],
    show g v = 1 by simp [g,bit,av]] at gsum
  have cap := PairTen.common_cap h ab
  omega

theorem impossible {M : Mat} (d : PairTen.Frame M) {a z w t : I}
    (az : M a z = false) (aw : M a w = false) (at' : M a t = false)
    (ha : row M allLines a = 12) (zw : z ≠ w) (zt : z ≠ t) (wt : w ≠ t)
    (hz : col M allLines z = 11) (hw : col M allLines w = 11) (ht : col M allLines t = 11)
    (rest : ∀ i, i ≠ a → row M allLines i ≤ 10) : False := by
  obtain ⟨b,u,v,ab,uv,au,av,bu,bv,hb,hu,hv,high⟩ := derive d az aw at' ha zw zt wt hz hw ht rest
  have lc := common9 d.reg ab uv au av bu bv (by omega)
  have lr := common9 d.flip.reg uv ab au bu av bv
    (show 22 ≤ col M allLines u + col M allLines v by omega)
  have massR := SignatureB.mass82 d.reg d.cap ab au bu lr (fun i ia _ => rest i ia)
  apply SignatureB.no_frame d.reg.1.1 d.reg.2.1.1 d.reg.2.1.2 ab uv au av bu lc lr massR
  intro i hi out
  have miss : M i u = false ∨ M i v = false := by
    cases m : M i u
    · exact .inl rfl
    cases n : M i v
    · exact .inr rfl
    exact False.elim (out (List.mem_filter.mpr ⟨memAll i,Bool.and_eq_true _ _ |>.mpr ⟨m,n⟩⟩))
  exact Nat.le_of_eq (high i (memOthers.mp hi).1 miss).symm

end Ten.SignatureA
#print axioms Ten.SignatureA.impossible
