module
public import Finalists8
public import TailCols8
public import LowMask8
@[expose] public section


namespace EightB.Tail
open MasksTail Digits

def shades (W : List Nat) : Nat :=
  addDigits ((List.range 10).map (fun j => holes W j == 6))

theorem shadesEq {W : List Nat} {k : Nat} (v : Valid W k) : shades W = lows W := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 10
  · rw [shades,get_digit _ j (by simpa),List.getElem_map,List.getElem_range, lowColsDirect v j hj]
    exact Bool.eq_iff_iff.mpr (by simp)
  · have hl : 2^10 ≤ (2^j : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    have hi : shades W < 2^10 := by
      simpa [shades] using Digits.bound ((List.range 10).map (fun j => holes W j == 6))
    have hw : lows W < 2^10 := by
      simpa [lows,low,columns] using Digits.bound ((columns W).map (fun x => ClearBits.pop x == 8))
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi hl),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw hl)]

def weakRows (W : List Nat) : List Nat :=
  let L := shades W
  W.filter (fun x => ClearBits.clear (L &&& x) != 0)

theorem weakEq {W : List Nat} (v : Valid W 3) : weakRows W = lowRows W := by
  rw [weakRows, shadesEq v, lowRows]
  apply List.filter_congr
  intro m hm
  have hx := v.bd m hm
  have hb : lows W &&& m < 2^14 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hc : ClearBits.clear (lows W &&& m) = 0 ↔ pc (lows W &&& m) ≤ 1 :=
    ClearBits.threshold 14 1 _ hb
  have hr := (v.low rfl).1
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, hc]
  omega

def weakTest (W : List Nat) : Bool :=
  let U := weakRows W
  (U.length == 4) && (List.range 10).all (fun j =>
    if holes W j == 6 then decide (3 ≤ holes U j) else holes U j == 1)

theorem weakOK {W : List Nat} (v : Valid W 3) : weakTest W = true := by
  have h := v.low rfl
  simp only [weakTest, weakEq v, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨h.2.1,?_⟩
  intro j hj
  have h1 := h.2.2 j (List.mem_range.mp hj)
  by_cases he : holes W j = 6
  · simp [he, h1.1 he]
  · simp [he, h1.2 he]

def keepLeaf (W : List Nat) : Bool :=
  (if cost W == 53 then weakTest W else true) &&
  (List.range 10).all (fun j => decide (5 ≤ holes W j ∧ holes W j ≤ 6)) &&
  decide (50 ≤ cost W ∧ cost W ≤ 53) &&
  decide (W.Pairwise (fun a b => rowKey a ≤ rowKey b))

theorem keepOK {W : List Nat} {k : Nat} (v : Valid W k) (s : Sorted W) :
    keepLeaf W = true := by
  have hc := v.cap
  have hs := v.sum
  simp only [keepLeaf, Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,fun j hj => v.cols j (List.mem_range.mp hj)⟩,by omega⟩,s⟩
  split
  · rename_i h
    have eq : cost W = 53 := eq_of_beq h
    exact weakOK (show Valid W 3 by rwa [show 3 = k by omega])
  · rfl

def leaf (W : List Nat) : Bool := if keepLeaf W then finalists.contains W else true

theorem leaf_ok (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50))
    {W : List Nat} {k : Nat} (h : leaf W = true) (v : Valid W k) (s : Sorted W) :
    EndOK W k := by
  simp [leaf,keepOK v s] at h
  have hu := mapOk W h
  rw [v.sum, Nat.add_sub_cancel_left] at hu
  exact hu

end EightB.Tail
