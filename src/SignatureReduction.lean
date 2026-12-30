module
public import NoHeavy
public import SignatureB
@[expose] public section

namespace PairTen
open Z15 Deletion Nine

variable {M : Mat} {a b i z w : I}
namespace Frame
variable (d : Frame M)
include d

theorem otherSmall (ha : row M allLines a = 12) (hb : row M allLines b = 11)
    (ab : a ≠ b) (ia : i ≠ a) (ib : i ≠ b) : row M allLines i ≤ 10 := by
  apply Nat.le_of_not_gt
  intro hi
  exact Ten.SignatureB.fewRows12 d.reg d.cap d.miss ab ia.symm ib.symm ha (by omega) hi

theorem cuts (ha : row M allLines a = 12) (hz : 11 ≤ col M allLines z) :
    M a z = false := by
  apply Classical.byContradiction
  intro no
  let S := outside (transpose M) z
  have nd : S.Nodup := List.filter_sublist.nodup nodupAll
  have mx (i : I) (hi : i ∈ S) : i ≠ a :=
    fun e => no (e ▸ (mem_out (transpose M) z i).mp hi)
  have l : S.length ≤ 4 := by
    have eq : col M allLines z + S.length = 15 := outsideLength (transpose M) z
    omega
  have lo : 6 + S.length * 9 ≤ total S (row M allLines) :=
    d.flip.missSum (a:=z) hz
  have ex : ∃ b ∈ S, 11 ≤ row M allLines b := by
    apply Classical.byContradiction
    intro none
    have sm := upper (s:=S) (f:=row M allLines) (g:=fun _ => 10)
      (fun i hi => Nat.le_of_not_gt (fun v => none ⟨i,hi,v⟩))
    rw [tot_const] at sm
    omega
  obtain ⟨b,hb,ge⟩ := ex
  have ab := (mx b hb).symm
  have be := Nat.le_antisymm (d.otherCap ha ab) ge
  have up := upper (s:=S.erase b) (f:=row M allLines) (g:=fun _ => 10)
    (fun i hi => d.otherSmall ha be ab (mx i (List.mem_of_mem_erase hi)) (nd.mem_erase_iff.mp hi).1)
  rw [tot_const,List.length_erase_of_mem hb] at up
  rw [peel hb] at lo
  have q := List.length_pos_of_mem hb
  omega

theorem second (ha : row M allLines a = 12) (hz : col M allLines z = 12) :
    ∃ b : I, a ≠ b ∧ M b z = false ∧ row M allLines b = 11 := by
  have az := d.cuts ha (show 11 ≤ col M allLines z by omega)
  let S := outside (transpose M) z
  have nd : S.Nodup := List.filter_sublist.nodup nodupAll
  have ma : a ∈ S := (mem_out (transpose M) z a).mpr az
  have l : S.length = 3 := Middle.out_three (transpose M) z hz
  have lo : 6 + S.length * 9 ≤ total S (row M allLines) :=
    d.flip.missSum (a:=z) (show 11 ≤ col M allLines z by omega)
  apply Classical.byContradiction
  intro no
  have up := upper (s:=S.erase a) (f:=row M allLines) (g:=fun _ => 10) (by
    intro b hb
    obtain ⟨ba,m⟩ := nd.mem_erase_iff.mp hb
    have cap := d.otherCap ha ba.symm
    have ne : row M allLines b ≠ 11 :=
      fun e => no ⟨b,ba.symm,(mem_out (transpose M) z b).mp m,e⟩
    omega)
  rw [tot_const,List.length_erase_of_mem ma,l] at up
  rw [peel ma] at lo
  omega

theorem medium (ha : row M allLines a = 12) (hb : row M allLines b = 11)
    (ab : a ≠ b) (az : M a z = false) (bz : M b z = false) (hz : col M allLines z = 12)
    (ia : i ≠ a) (ib : i ≠ b) (iz : M i z = false) : 10 ≤ row M allLines i := by
  let S := outside (transpose M) z
  have nd : S.Nodup := List.filter_sublist.nodup nodupAll
  have ma : a ∈ S := (mem_out (transpose M) z a).mpr az
  have mb : b ∈ S.erase a := nd.mem_erase_iff.mpr
    ⟨ab.symm,(mem_out (transpose M) z b).mpr bz⟩
  have mi : i ∈ (S.erase a).erase b := (nd.erase a).mem_erase_iff.mpr
    ⟨ib,nd.mem_erase_iff.mpr ⟨ia,(mem_out (transpose M) z i).mpr iz⟩⟩
  have l : S.length = 3 := Middle.out_three (transpose M) z hz
  have lo : 6 + S.length * 9 ≤ total S (row M allLines) :=
    d.flip.missSum (a:=z) (show 11 ≤ col M allLines z by omega)
  have rem : ((S.erase a).erase b).erase i = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_erase_of_mem mi,List.length_erase_of_mem mb,List.length_erase_of_mem ma,l]
  rw [peel ma,peel mb,peel mi,rem,tot_nil] at lo
  omega

theorem medium11 (ha : row M allLines a = 12)
    (az : M a z = false) (hz : col M allLines z = 11)
    (mx : ∀ j, j ≠ a → M j z = false → row M allLines j ≤ 10)
    (ia : i ≠ a) (iz : M i z = false) : 10 ≤ row M allLines i := by
  let S := outside (transpose M) z
  have nd : S.Nodup := List.filter_sublist.nodup nodupAll
  have ma : a ∈ S := (mem_out (transpose M) z a).mpr az
  have mi : i ∈ S.erase a := nd.mem_erase_iff.mpr
    ⟨ia,(mem_out (transpose M) z i).mpr iz⟩
  have l : S.length = 4 := out_four (transpose M) z hz
  have lo : 6 + S.length * 9 ≤ total S (row M allLines) :=
    d.flip.missSum (a:=z) (show 11 ≤ col M allLines z by omega)
  have up := upper (s:=(S.erase a).erase i) (f:=row M allLines) (g:=fun _ => 10) (by
    intro j hj
    obtain ⟨ja,m⟩ := nd.mem_erase_iff.mp (List.mem_of_mem_erase hj)
    exact mx j ja ((mem_out (transpose M) z j).mp m))
  rw [tot_const,List.length_erase_of_mem mi,List.length_erase_of_mem ma,l] at up
  rw [peel ma,peel mi] at lo
  omega
end Frame
end PairTen
#print axioms PairTen.Frame.cuts
#print axioms PairTen.Frame.medium11
