module
public import GraphCounts
@[expose] public section


/-! The uncolored row is determined by the three low classes alone.
    Its high support is exactly the set of columns of summed degree four. -/
namespace Review73
open Phase72 Phase73 Z15Review71 Phase72.DM

def edgeTotal (T : List Nat) (j : Nat) :=
  countCol (classRows T 0) j + countCol (classRows T 1) j + countCol (classRows T 2) j

theorem graph_degree (T : List Nat) (g : GraphCounts T) :
    ∃ s, (T.filter fun m => (m &&& 7) == 0) = [s] ∧
      pc 8 s = 3 ∧ s < 256 ∧ s &&& 7 = 0 ∧
      ∀ j, 3 ≤ j → j < 8 →
        (edgeTotal T j = 4 ∨ edgeTotal T j = 5) ∧
        (s.testBit j = true ↔ edgeTotal T j = 4) := by
  obtain ⟨s,eq,p⟩ := g.split
  have h : s ∈ T.filter (fun m => (m &&& 7) == 0) := by rw [eq]; simp
  obtain ⟨mem,m⟩ := List.mem_filter.mp h
  refine ⟨s,eq,g.wt s mem,g.bd s mem,by simpa using m,?_⟩
  intro j lo hi
  have q := g.cap j hi
  have a : bit 3 j = 0 := by
    unfold bit
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2^3)
      (Nat.pow_le_pow_right (by decide) lo))]
    rfl
  have b : bit 5 j = 0 := by
    unfold bit
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 5 < 2^3)
      (Nat.pow_le_pow_right (by decide) lo))]
    rfl
  have same : countCol (classRows T 0 ++ classRows T 1 ++ classRows T 2 ++ [s]) j =
      countCol T j := (p.filter _).length_eq
  rw [countCol_sum,sm_cons,sm_cons,a,b,Nat.zero_add,Nat.zero_add,← countCol_sum,← same] at q
  rw [countCol_sum,sm_append,sm_append,sm_append,← countCol_sum,← countCol_sum,
    ← countCol_sum,sm_cons,show sm [] (fun m => bit m j) = 0 by rfl,Nat.add_zero] at q
  change edgeTotal T j + bit s j = 5 at q
  unfold bit at q
  cases e : s.testBit j <;> simp [e] at q ⊢ <;> omega

end Review73
#print axioms Review73.graph_degree
