module
public import NineBase
public import NineCap
@[expose] public section


/-!
A failure of the degree-eleven omitted-column rule entails a dense 14×11
incidence block. All conditions here are derived from the original matrix.
-/
namespace Nine
open Z15 Deletion

def inside (M : Mat) (a : I) := allLines.filter (M a)
def rest (a : I) := allLines.erase a

structure PivotBlock (M : Mat) (a : I) : Prop where
  high : row M allLines a = 11
  lenI : (inside M a).length = 11
  lenR : (rest a).length = 14
  rows : ∀ x ∈ rest a, 5 ≤ row M (inside M a) x ∧ row M (inside M a) x ≤ 9
  cols : ∀ j ∈ inside M a, 8 ≤ col M (rest a) j ∧ col M (rest a) j ≤ 10
  pairs : ∀ x ∈ rest a, ∀ y ∈ rest a, x ≠ y → meet M (inside M a) x y ≤ 6
  triples : ∀ x ∈ rest a, ∀ y ∈ rest a, ∀ z ∈ rest a,
    x ≠ y → x ≠ z → y ≠ z → meet M ((inside M a).filter (M x)) y z ≤ 3
  heavy : 94 ≤ total (rest a) (row M (inside M a))
  balance : total (rest a) (row M (inside M a)) +
    total (outside M a) (col M allLines) = 135

variable {M : Mat} {a : I}

theorem pair_inside (M : Mat) (a x : I) :
    (inside M a).filter (M x) = common M a x := by
  simp [inside,common,List.filter_filter,Bool.and_comm]

theorem inside_rows (h : Regular M 11 11) (hi : row M allLines a = 11)
    (x : I) (hx : x ∈ rest a) :
    5 ≤ row M (inside M a) x ∧ row M (inside M a) x ≤ 9 := by
  constructor
  · have lo := h.2.1.1 x
    have split : row M (inside M a) x + row M (outside M a) x = row M allLines x :=
      partition allLines (M a) (bit M x)
    have q := upper (s := outside M a) (f := bit M x) (g := fun _ => 1)
      (fun j _ => by unfold bit; split <;> decide)
    rw [tot_const,out_four M a hi] at q
    change row M (outside M a) x ≤ 4 * 1 at q
    omega
  · rw [count_bit,pair_inside]
    exact common_cap h (Ne.symm (nodupAll.mem_erase_iff.mp hx).1)

theorem inside_incidence (M : Mat) (a j : I) (hj : j ∈ inside M a) :
    col M allLines j = 1 + col M (rest a) j := by
  have eq : col M allLines j = bit M a j + col M (rest a) j := peel (memAll a) _
  simpa only [bit,(List.mem_filter.mp hj).2,↓reduceIte] using eq

theorem inside_cols (h : Regular M 11 11) (a j : I) (hj : j ∈ inside M a) :
    8 ≤ col M (rest a) j ∧ col M (rest a) j ≤ 10 := by
  have := h.2.1.2 j
  have := h.2.2.2.2 j
  have := inside_incidence M a j hj
  omega

theorem inside_bal (h : Regular M 11 11) (hi : row M allLines a = 11) :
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

theorem inside_pairs (h : Regular M 11 11) (x : I) (hx : x ∈ rest a)
    (y : I) (hy : y ∈ rest a) (xy : x ≠ y) :
    meet M (inside M a) x y ≤ 6 := by
  rw [← filter_row,pair_inside,count_bit]
  exact triple_at_most_six M h.1.1 h.2.1.2 a x y
    (Ne.symm (nodupAll.mem_erase_iff.mp hx).1) (nodupAll.mem_erase_iff.mp hy).1 xy.symm

theorem inside_triples (h : Regular M 11 11) (x : I) (hx : x ∈ rest a)
    (y : I) (hy : y ∈ rest a) (z : I) (hz : z ∈ rest a)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    meet M ((inside M a).filter (M x)) y z ≤ 3 := by
  rw [pair_inside]
  exact h.1.1 a x y z (Ne.symm (nodupAll.mem_erase_iff.mp hx).1)
    (nodupAll.mem_erase_iff.mp hy).1 xy.symm (nodupAll.mem_erase_iff.mp hz).1 xz.symm yz

/-- Equality in a pair bound forces all six columns to have weight eight
in the projected block and every other projected row to meet them in three. -/
theorem inside_pair_six (h : Regular M 11 11) (x : I) (hx : x ∈ rest a)
    (y : I) (hy : y ∈ rest a) (xy : x ≠ y)
    (six : meet M (inside M a) x y = 6) :
    let S := ((inside M a).filter (M x)).filter (M y)
    (∀ j ∈ S, col M (rest a) j = 8) ∧
    (∀ z ∈ rest a, x ≠ z → y ≠ z → row M S z = 3) := by
  rw [← filter_row,pair_inside,count_bit] at six
  rw [pair_inside]
  obtain ⟨hits,weights⟩ := triple_equality M h.1.1 h.2.1.2 a x y
    (Ne.symm (nodupAll.mem_erase_iff.mp hx).1) (nodupAll.mem_erase_iff.mp hy).1 xy.symm six
  constructor
  · intro j hj
    have mem : j ∈ inside M a := by
      rw [← pair_inside] at hj
      exact (List.mem_filter.mp (List.mem_filter.mp hj).1).1
    have := weights j hj
    have := inside_incidence M a j mem
    omega
  · intro z hz xz yz
    exact hits z ((nodupOthers a x).mem_erase_iff.mpr ⟨yz.symm,
      memOthers.mpr ⟨(nodupAll.mem_erase_iff.mp hz).1,xz.symm⟩⟩)

theorem block_of_fail (h : Regular M 11 11) (bad : ¬ Rule M) : ∃ a, PivotBlock M a := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro a hi
  apply Nat.le_of_not_gt
  intro low
  have bal := inside_bal h hi
  exact none ⟨a, hi, (count_bit M allLines a).symm.trans hi, lenErase a,
    inside_rows h hi, inside_cols h a, inside_pairs h, inside_triples h, by omega, bal⟩

end Nine
#print axioms Nine.block_of_fail
#print axioms Nine.inside_pair_six
