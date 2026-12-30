module
public import EightCommon
public import TenLocal
public import ThreePivot
@[expose] public section


namespace TenPivot
open Z15 Deletion TenCount
variable {M : Mat}

def inside (M : Mat) (a : I) := allLines.filter (M a)
def rest (a : I) := allLines.erase a

theorem common_eq (M : Mat) (a b : I) :
    row M (inside M a) b = (common M a b).length := by
  rw [count_bit]
  simp only [inside,common,List.filter_filter,Bool.and_comm]

theorem short (h : Regular M 10 10) (a : I) (hk : row M (lowCols M) a ≤ 3)
    (b : I) (hb : b ∈ rest a) : row M (inside M a) b ≤ 7 := by
  rw [common_eq]
  apply Nat.le_of_not_gt
  intro big
  have ab := Ne.symm (nodupAll.mem_erase_iff.mp hb).1
  let C := (common M a b).take 8
  let low := fun j => col M allLines j == 9
  have len : C.length = 8 := List.length_take_of_le big
  have nd : (C.filter low).Nodup := List.filter_sublist.nodup
    ((List.take_sublist 8 _).nodup (List.filter_sublist.nodup nodupAll))
  have sub : C.filter low ⊆ (lowCols M).filter (M a) := by
    intro j hj
    obtain ⟨m,l⟩ := List.mem_filter.mp hj
    have hit := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_of_mem_take m)).2).1
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨memAll j,l⟩,hit⟩
  rw [count_bit] at hk
  have b3 := nd.length_le_of_subset sub
  have bound := EightCommon.common76 h.1.1 h.2.2.2.2 ab big
  have eq := congr_total (L := C)
    (f := fun j => col M allLines j + if low j then 1 else 0) (g := fun _ => 10)
    (fun j _ => by
      have lo := h.2.1.2 j
      have hi := h.2.2.2.2 j
      simp only [low,beq_iff_eq]
      split <;> omega)
  rw [tot_add,filter_count,tot_const,len] at eq
  change total C (col M allLines) ≤ 76 at bound
  omega

def Good (M : Mat) (a : I) : Prop :=
  row M allLines a = 10 ∧ row M (lowCols M) a ≤ 3 ∧
  (row M (lowCols M) a = 3 → ∃ b ∈ rest a, row M (inside M a) b ≤ 5)

def Projected (M : Mat) (a : I) : Prop :=
  (inside M a).length = 10 ∧ (rest a).length = 14 ∧
  TenLocal.Local M (rest a) (inside M a) ∧
  (∀ x ∈ rest a, row M (inside M a) x ≤ 7) ∧
  total (rest a) (row M (inside M a)) + row M (lowCols M) a = 90 ∧
  87 ≤ total (rest a) (row M (inside M a)) ∧
  4 ≤ ((rest a).filter fun i => row M (inside M a) i == 7).length

theorem projected (h : Regular M 10 10) {a : I} (ha : Good M a) : Projected M a := by
  obtain ⟨wt,hk,extra⟩ := ha
  have len : (rest a).length = 14 := by
    rw [rest,List.length_erase_of_mem (memAll a),allLines,List.length_finRange]
  have eq : total (rest a) (row M (inside M a)) + row M (lowCols M) a = 90 :=
    projected_mass h a wt
  have cap := short h a hk
  refine ⟨(count_bit M allLines a).symm.trans wt, len, TenLocal.local_conditions h a wt,
    cap,eq, by omega, ?_⟩
  let f := row M (inside M a)
  let p := fun i => f i == 7
  let g := fun i => 6 + if p i then 1 else 0
  have per : ∀ x ∈ rest a, f x ≤ g x := by
    intro x hx
    have le : f x ≤ 7 := cap x hx
    simp only [g,p,beq_iff_eq]
    split <;> omega
  have bound : total (rest a) g = 84 + ((rest a).filter p).length := by
    unfold g
    rw [tot_add,filter_count,tot_const,len]
  change total (rest a) f + row M (lowCols M) a = 90 at eq
  change 4 ≤ ((rest a).filter p).length
  by_cases k : row M (lowCols M) a = 3
  · obtain ⟨b,hb,le⟩ := extra k
    have sb : f b ≤ 5 := le
    have bg : 6 ≤ g b := Nat.le_add_right _ _
    have other := upper (s := (rest a).erase b) (f := f) (g := g)
      (fun i hi => per i (List.mem_of_mem_erase hi))
    rw [peel hb] at bound eq
    omega
  · have := upper per
    omega

theorem transpose_regular (h : Regular M 10 10) : Regular (transpose M) 10 10 := by
  have w := (count_transpose M).trans h.1.2
  exact ⟨⟨safe_transpose M h.1.1,w⟩,⟨h.2.1.2,h.2.1.1⟩,exceeds9 _ w,⟨h.2.2.2.2,h.2.2.2.1⟩⟩

end TenPivot
#print axioms TenPivot.projected
