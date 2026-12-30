module
public import Heavy13
public import FewRows12
@[expose] public section


namespace PairTen
open Z15 Deletion Nine
variable {M : Mat} {a b z : I}

def Miss (M : Mat) : Prop := ∀ a : I, 11 ≤ row M allLines a →
  6 ≤ total (outside M a) (fun j => col M allLines j - 9)
structure Frame (M : Mat) : Prop where
  reg : Regular M 12 13
  cap : Cap M 12
  miss : Miss M
  missT : Miss (transpose M)

theorem outsideLength (M : Mat) (a : I) :
    row M allLines a + (outside M a).length = 15 := by
  have p := partition allLines (M a) (fun _ => 1)
  rw [tot_const,tot_const,tot_const,show allLines.length = 15 from List.length_finRange] at p
  rw [count_bit]
  unfold outside
  omega

theorem massOut (h : Regular M 12 13) (a : I) :
    total (outside M a) (fun j => col M allLines j - 9) + (outside M a).length * 9 =
    total (outside M a) (col M allLines) := by
  rw [← tot_const,← tot_add]
  apply congr_total
  intro j _
  exact Nat.sub_add_cancel (h.2.1.2 j)

theorem missOf (h : Regular M 12 13) (none : ¬ Heavy M) : Miss M := by
  intro a ha
  apply Nat.le_of_not_gt
  intro low
  have me := massOut h a
  have ol := outsideLength M a
  have bal : total (inside M a) (col M allLines) + total (outside M a) (col M allLines) =
      146 := (partition allLines (M a) (col M allLines)).trans
        ((mass M allLines allLines).symm.trans h.1.2)
  have eq := congr_total (L := inside M a)
    (f := col M allLines) (g := fun j => 1 + col M (rest a) j) (inside_incidence M a)
  have len : (inside M a).length = row M allLines a := (count_bit M allLines a).symm
  rw [tot_add,tot_const,len,← mass M (rest a) (inside M a)] at eq
  have b := h.2.2.2.1 a
  have nd : (inside M a).Nodup := List.filter_sublist.nodup nodupAll
  have hit (j : I) (m : j ∈ inside M a) := (List.mem_filter.mp m).2
  rcases (show row M allLines a = 11 ∨ row M allLines a = 12 ∨
      row M allLines a = 13 by omega) with e|e|e
  · exact none ⟨a,inside M a,nd,len.trans e,hit,by omega⟩
  · exact none (drop_one nd (len.trans e) hit (by omega))
  · exact none (heavy13 h a e)

theorem frame (h : Regular M 12 13) (none : ¬ Heavy M) (noneT : ¬ Heavy (transpose M)) :
    Frame M := by
  refine ⟨h,⟨?_,?_⟩,missOf h none,missOf (Middle.flip h) noneT⟩
  · intro i
    have hi := h.2.2.2.1 i
    have ne : row M allLines i ≠ 13 := fun e => none (heavy13 h i e)
    omega
  · intro j
    have hi := h.2.2.2.2 j
    have ne : col M allLines j ≠ 13 := fun e => noneT (heavy13 (Middle.flip h) j e)
    omega

namespace Frame
variable (d : Frame M)
include d

theorem flip : Frame (transpose M) :=
  ⟨Middle.flip d.reg,⟨d.cap.2,d.cap.1⟩,d.missT,d.miss⟩

theorem missSum (hi : 11 ≤ row M allLines a) :
    6 + (outside M a).length * 9 ≤ total (outside M a) (col M allLines) := by
  rw [← massOut d.reg]
  exact Nat.add_le_add_right (d.miss a hi) _

theorem share (ha : 11 ≤ row M allLines a) (hb : 11 ≤ row M allLines b) :
    ∃ j : I, M a j = false ∧ M b j = false := by
  apply Classical.byContradiction
  intro no
  let e := fun j => col M allLines j - 9
  let f := fun i j => if M i j then 0 else e j
  have eq (i : I) (S : List I) : total S (f i) = total (S.filter fun j => ! M i j) e := by
    exact (Ten.SignatureB.missed M i S e).symm
  have s := upper (s:=allLines) (f:=fun j => f a j + f b j + 9)
    (g:=col M allLines) (by
      intro j _
      have m := d.reg.2.1.2 j
      cases x : M a j <;> cases y : M b j
      · exact False.elim (no ⟨j,x,y⟩)
      all_goals simp [f,e,x,y]; omega)
  rw [tot_add,tot_add,tot_const,eq,eq,show allLines.length = 15 from List.length_finRange,
      ← mass M allLines allLines] at s
  change total (outside M a) e + total (outside M b) e + 15 * 9 ≤ weight M at s
  rw [d.reg.1.2] at s
  have ma : 6 ≤ total (outside M a) e := d.miss a ha
  have mb : 6 ≤ total (outside M b) e := d.miss b hb
  omega

theorem otherCap (ha : row M allLines a = 12) (ab : a ≠ b) :
    row M allLines b ≤ 11 := by
  apply Nat.le_of_not_gt
  intro hb
  obtain ⟨j,m,n⟩ := d.share (show 11 ≤ row M allLines a by omega)
    (show 11 ≤ row M allLines b by omega)
  have q : row M allLines a + row M allLines b ≤ 23 :=
    omitted_pair d.flip.reg m n ab
  omega

theorem together (ha : row M allLines a = 12) (hb : row M allLines b = 11)
    (ab : a ≠ b) (az : M a z = false) (bz : M b z = false) :
    (common M a b).length = 9 ∧ ∀ j, M a j = false → M b j = false → j = z := by
  let f := fun j => bit M a j + bit M b j
  let g := fun j => 1 + bit M a j * bit M b j
  have fullF : total allLines f = 23 := by
    unfold f
    rw [tot_add]
    change row M allLines a + row M allLines b = 23
    omega
  have fullG : total allLines g = 15 + (common M a b).length := by
    unfold g
    rw [tot_add,tot_const,show allLines.length = 15 from List.length_finRange]
    change 15 * 1 + meet M allLines a b = _
    rw [← filter_row,count_bit]
    change 15 * 1 + ((inside M a).filter _).length = _
    rw [pair_inside]
  have step (S : List I) : total S f ≤ total S g := by
    apply upper
    intro j _
    cases u : M a j <;> cases v : M b j <;> simp [f,g,bit,u,v]
  rw [peel (memAll z),show f z = 0 by simp [f,bit,az,bz]] at fullF
  rw [peel (memAll z),show g z = 1 by simp [g,bit,az]] at fullG
  have c := common_cap d.reg ab
  have q := step (allLines.erase z)
  refine ⟨by omega,?_⟩
  intro j aj bj
  apply Classical.byContradiction
  intro jz
  have m : j ∈ allLines.erase z := nodupAll.mem_erase_iff.mpr ⟨jz,memAll j⟩
  rw [peel m,show f j = 0 by simp [f,bit,aj,bj]] at fullF
  rw [peel m,show g j = 1 by simp [g,bit,aj]] at fullG
  have s := step ((allLines.erase z).erase j)
  omega
end Frame
end PairTen
#print axioms PairTen.Frame.together
#print axioms PairTen.frame
