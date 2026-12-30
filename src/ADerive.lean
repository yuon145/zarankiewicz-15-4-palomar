module
public import NoHeavy
@[expose] public section


/-!
Under the no-94 hypothesis, a degree-11 column missing the distinguished
degree-12 row must miss three further rows of degree 10. Three such
columns therefore miss nine incidences among only eight degree-10 rows.
The counting argument below also avoids choosing their order.
-/
namespace Ten.SignatureA
open Z15 Deletion Nine

variable {M : Mat} {a z : I}

theorem ten_of_miss (d : PairTen.Frame M)
    (az : M a z = false) (ha : row M allLines a = 12) (hz : col M allLines z = 11)
    (rest : ∀ i, i ≠ a → row M allLines i ≤ 10)
    (b : I) (ba : b ≠ a) (bz : M b z = false) : row M allLines b = 10 := by
  let L := outside (transpose M) z
  have n : L.Nodup := List.filter_sublist.nodup nodupAll
  have sz : L.length = 4 := out_four (transpose M) z hz
  have lb : 6 + L.length * 9 ≤ total L (row M allLines) :=
    d.flip.missSum (a:=z) (Nat.le_of_eq hz.symm)
  have ma : a ∈ L := (mem_out _ _ _).mpr az
  have mb : b ∈ L.erase a := n.mem_erase_iff.mpr ⟨ba,(mem_out _ _ _).mpr bz⟩
  have rb := rest b ba
  rw [peel ma,peel mb,sz] at lb
  have rem := upper (s:=(L.erase a).erase b) (f:=row M allLines) (g:=fun _ => 10)
    (fun i hi => rest _ (n.mem_erase_iff.mp (List.mem_of_mem_erase hi)).1)
  rw [tot_const,List.length_erase_of_mem mb,List.length_erase_of_mem ma,sz] at rem
  omega

theorem derive {M : Mat} (d : PairTen.Frame M) {a z w t : I}
    (az : M a z = false) (aw : M a w = false) (at' : M a t = false)
    (ha : row M allLines a = 12) (zw : z ≠ w) (zt : z ≠ t) (wt : w ≠ t)
    (hz : col M allLines z = 11) (hw : col M allLines w = 11) (ht : col M allLines t = 11)
    (rest : ∀ i, i ≠ a → row M allLines i ≤ 10) :
    ∃ b u v : I, a ≠ b ∧ u ≠ v ∧ M a u = false ∧ M a v = false ∧
      M b u = false ∧ M b v = false ∧ row M allLines b = 10 ∧
      col M allLines u = 11 ∧ col M allLines v = 11 ∧
      (∀ i, i ≠ a → (M i u = false ∨ M i v = false) → row M allLines i = 10) := by
  have mz := ten_of_miss d az ha hz rest
  have mw := ten_of_miss d aw ha hw rest
  have mt := ten_of_miss d at' ha ht rest
  apply Classical.byContradiction
  intro no
  have step (i : I) (hi : i ∈ allLines.erase a) :
      12 ≤ row M allLines i + bit M i z + bit M i w + bit M i t := by
    have ia := (nodupAll.mem_erase_iff.mp hi).1
    have lo := d.reg.2.1.1 i
    have p : M i z = false → M i w = false → False := fun iz iw =>
      no ⟨i,z,w,ia.symm,zw,az,aw,iz,iw,mz i ia iz,hz,hw,
        fun j ja r => r.elim (mz j ja) (mw j ja)⟩
    have q : M i z = false → M i t = false → False := fun iz it =>
      no ⟨i,z,t,ia.symm,zt,az,at',iz,it,mz i ia iz,hz,ht,
        fun j ja r => r.elim (mz j ja) (mt j ja)⟩
    have r : M i w = false → M i t = false → False := fun iw it =>
      no ⟨i,w,t,ia.symm,wt,aw,at',iw,it,mw i ia iw,hw,ht,
        fun j ja r => r.elim (mw j ja) (mt j ja)⟩
    have pos : ∀ x : Bool, x ≠ false → x = true := by decide
    cases iz : M i z
    · have iw : M i w = true := pos _ (p iz)
      have it : M i t = true := pos _ (q iz)
      simp [bit,iz,iw,it,mz i ia iz]
    cases iw : M i w
    · have it : M i t = true := pos _ (r iw)
      simp [bit,iz,iw,it,mw i ia iw]
    cases it : M i t
    · simp [bit,iz,iw,it,mt i ia it]
    · simp [bit,iz,iw,it]; omega
  have sum := upper (s:=allLines.erase a) (f:=fun _ => 12)
    (g:=fun i => row M allLines i + bit M i z + bit M i w + bit M i t) step
  rw [tot_const,lenErase,tot_add,tot_add,tot_add] at sum
  have mass := d.reg.1.2
  unfold weight at mass
  rw [peel (memAll a),ha] at mass
  unfold col at hz hw ht
  rw [peel (memAll a),show bit M a z = 0 by simp [bit,az]] at hz
  rw [peel (memAll a),show bit M a w = 0 by simp [bit,aw]] at hw
  rw [peel (memAll a),show bit M a t = 0 by simp [bit,at']] at ht
  omega

end Ten.SignatureA
#print axioms Ten.SignatureA.derive
