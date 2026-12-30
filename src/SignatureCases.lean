module
public import SignatureReduction
@[expose] public section


namespace PairTen
open Z15 Deletion Nine
variable {M : Mat} {a b i z w : I}

/-- If the opposite side has no line of degree twelve, all its high lines
are exactly the three columns missed by the degree-twelve pivot. -/
theorem Frame.caseA (d : Frame M) (ha : row M allLines a = 12)
    (single : ∀ j, col M allLines j ≤ 11) :
    ∃ z w t : I, M a z = false ∧ M a w = false ∧ M a t = false ∧
      z ≠ w ∧ z ≠ t ∧ w ≠ t ∧
      col M allLines z = 11 ∧ col M allLines w = 11 ∧ col M allLines t = 11 ∧
      ∀ i, i ≠ a → row M allLines i ≤ 10 := by
  have rest (i : I) (ia : i ≠ a) : row M allLines i ≤ 10 := by
    apply Nat.le_of_not_gt
    intro ge
    have hi := Nat.le_antisymm (d.otherCap ha ia.symm) ge
    obtain ⟨z,az,iz⟩ := d.share (show 11 ≤ row M allLines a by omega) ge
    have un := (d.together ha hi ia.symm az iz).2
    have l := out_four M i hi
    have nd : (outside M i).Nodup := List.filter_sublist.nodup nodupAll
    have m := (mem_out M i z).mpr iz
    have mx := upper (s:=(outside M i).erase z) (f:=col M allLines) (g:=fun _ => 10) (by
      intro j hj
      obtain ⟨jz,me⟩ := nd.mem_erase_iff.mp hj
      apply Nat.le_of_not_gt
      intro u
      exact jz (un j (d.cuts ha u) ((mem_out M i j).mp me)))
    rw [tot_const,List.length_erase_of_mem m,l] at mx
    have lo := d.missSum ge
    rw [l,peel m] at lo
    have c := single z
    omega
  have len := Middle.out_three M a ha
  have nd : (outside M a).Nodup := List.filter_sublist.nodup nodupAll
  have lo := d.missSum (show 11 ≤ row M allLines a by omega)
  have all (z : I) (m : z ∈ outside M a) : col M allLines z = 11 := by
    have mx := upper (s:=(outside M a).erase z) (f:=col M allLines) (g:=fun _ => 11)
      (fun j _ => single j)
    rw [tot_const,List.length_erase_of_mem m,len] at mx
    rw [peel m] at lo
    have c := single z
    omega
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil (outside M a)
    (by intro e; rw [e] at len; contradiction)
  obtain ⟨w,t,zw,zt,wt,mw,mt,_⟩ := by
    have le := (show 34 ≤ total (outside M a) (fun _ => 12) by rw [tot_const,len];decide)
    exact Middle.name_tail _ nd len z mz _ le
  exact ⟨z,w,t,(mem_out M a z).mp mz,(mem_out M a w).mp mw,(mem_out M a t).mp mt,
    zw,zt,wt,all z mz,all w mw,all t mt,rest⟩

/-- Two opposite lines have degree twelve. Select the two degree-eleven
partners and certify all local hypotheses needed for the common-frame test. -/
theorem Frame.caseB (d : Frame M) (ha : row M allLines a = 12)
    (hz : col M allLines z = 12) :
    ∃ b w : I, a ≠ b ∧ z ≠ w ∧ M a z = false ∧ M a w = false ∧ M b z = false ∧
      (common M a b).length = 9 ∧ (common (transpose M) z w).length = 9 ∧
      (∀ i, i ≠ a → i ≠ b → row M allLines i ≤ 10) ∧
      (∀ i ∈ others a b, i ∉ common (transpose M) z w → 10 ≤ row M allLines i) := by
  have az := d.cuts ha (show 11 ≤ col M allLines z by omega)
  obtain ⟨b,ab,bz,hb⟩ := d.second ha hz
  obtain ⟨w,zw,aw,hw⟩ := d.flip.second (a:=z) (z:=a) hz ha
  obtain ⟨lc,un⟩ := d.together ha hb ab az bz
  have lr := (d.flip.together (a:=z) (b:=w) (z:=a) hz hw zw az aw).1
  have other (i : I) (ia : i ≠ a) (ib : i ≠ b) := d.otherSmall ha hb ab ia ib
  refine ⟨b,w,ab,zw,az,aw,bz,lc,lr,other,?_⟩
  intro i hi no
  obtain ⟨ia,ib⟩ := memOthers.mp hi
  by_cases iz : M i z = false
  · exact d.medium ha hb ab az bz hz ia ib iz
  have iw : M i w = false := by
    cases e : M i w
    · rfl
    · exfalso
      apply no
      have yes : M i z = true := by
        cases p : M i z
        · exact False.elim (iz p)
        · rfl
      exact List.mem_filter.mpr ⟨memAll _,(Bool.and_eq_true _ _).mpr ⟨yes,e⟩⟩
  have mx (j : I) (ja : j ≠ a) (jw : M j w = false) : row M allLines j ≤ 10 := by
    apply other j ja
    intro jb
    exact zw (un w aw (jb ▸ jw)).symm
  exact d.medium11 ha aw hw mx ia iw
end PairTen
#print axioms PairTen.Frame.caseA
#print axioms PairTen.Frame.caseB
