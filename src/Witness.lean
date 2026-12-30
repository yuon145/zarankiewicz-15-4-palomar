module
public import Z15
@[expose] public section


/-!
The 145-entry lower bound certificate of pinetail-a (2026-12-09).
https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/zarankiewicz/zarankiewicz-15-4-lower-145.yml
The bit of value 2^j represents column j, hence each digit string here
is the reversal of the original row. Every row and column is zero based.
-/
namespace Z15.Witness

def masks : List Nat :=
  [0b001111011011100,
   0b001111111100010,
   0b110011111011001,
   0b000111101110101,
   0b111110001101101,
   0b111111100011010,
   0b010110110011111,
   0b111001111000111,
   0b110101011101110,
   0b100011110101111,
   0b011001001111111,
   0b101100101111011,
   0b111110010110011,
   0b101010111110100,
   0b011101110110100]

def mask (i : I) := masks.getD i.val 0
def W : Mat := fun i j => (mask i).testBit j.val

theorem count : weight W = 145 := by decide +kernel

-- Each theorem covers all 15^3 triples of remaining row indices.
set_option maxHeartbeats 5000000
theorem row0 : ∀ b x y : I, 0 ≠ b → x ≠ 0 → x ≠ b → y ≠ 0 → y ≠ b → x ≠ y →
    ((tripleCols W 0 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row1 : ∀ b x y : I, 1 ≠ b → x ≠ 1 → x ≠ b → y ≠ 1 → y ≠ b → x ≠ y →
    ((tripleCols W 1 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row2 : ∀ b x y : I, 2 ≠ b → x ≠ 2 → x ≠ b → y ≠ 2 → y ≠ b → x ≠ y →
    ((tripleCols W 2 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row3 : ∀ b x y : I, 3 ≠ b → x ≠ 3 → x ≠ b → y ≠ 3 → y ≠ b → x ≠ y →
    ((tripleCols W 3 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row4 : ∀ b x y : I, 4 ≠ b → x ≠ 4 → x ≠ b → y ≠ 4 → y ≠ b → x ≠ y →
    ((tripleCols W 4 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row5 : ∀ b x y : I, 5 ≠ b → x ≠ 5 → x ≠ b → y ≠ 5 → y ≠ b → x ≠ y →
    ((tripleCols W 5 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row6 : ∀ b x y : I, 6 ≠ b → x ≠ 6 → x ≠ b → y ≠ 6 → y ≠ b → x ≠ y →
    ((tripleCols W 6 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row7 : ∀ b x y : I, 7 ≠ b → x ≠ 7 → x ≠ b → y ≠ 7 → y ≠ b → x ≠ y →
    ((tripleCols W 7 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row8 : ∀ b x y : I, 8 ≠ b → x ≠ 8 → x ≠ b → y ≠ 8 → y ≠ b → x ≠ y →
    ((tripleCols W 8 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row9 : ∀ b x y : I, 9 ≠ b → x ≠ 9 → x ≠ b → y ≠ 9 → y ≠ b → x ≠ y →
    ((tripleCols W 9 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row10 : ∀ b x y : I, 10 ≠ b → x ≠ 10 → x ≠ b → y ≠ 10 → y ≠ b → x ≠ y →
    ((tripleCols W 10 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row11 : ∀ b x y : I, 11 ≠ b → x ≠ 11 → x ≠ b → y ≠ 11 → y ≠ b → x ≠ y →
    ((tripleCols W 11 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row12 : ∀ b x y : I, 12 ≠ b → x ≠ 12 → x ≠ b → y ≠ 12 → y ≠ b → x ≠ y →
    ((tripleCols W 12 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row13 : ∀ b x y : I, 13 ≠ b → x ≠ 13 → x ≠ b → y ≠ 13 → y ≠ b → x ≠ y →
    ((tripleCols W 13 b x).filter (W y)).length ≤ 3 := by decide +kernel
theorem row14 : ∀ b x y : I, 14 ≠ b → x ≠ 14 → x ≠ b → y ≠ 14 → y ≠ b → x ≠ y →
    ((tripleCols W 14 b x).filter (W y)).length ≤ 3 := by decide +kernel

theorem valid : NoFour W ∧ weight W = 145 := by
  refine ⟨(noFour_iff W).mpr ?_,count⟩
  intro a
  have ha : a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := memAll a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14

end Z15.Witness

#print axioms Z15.Witness.valid
