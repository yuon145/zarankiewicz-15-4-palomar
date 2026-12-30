module
public import Path73
public import NoDouble
@[expose] public section


/-! Pair constraints on the tail after 3,5,25,41. In particular,
pulling one *position* to the front by a permutation cannot suppress a
pair condition, even if the two masks happen to have the same value. -/
namespace Phase73
open Phase72 Z15Review71

def GoodPair (a m : Nat) : Prop :=
  5 ≤ pc 8 (3 ||| a ||| m) ∧ 5 ≤ pc 8 (5 ||| a ||| m)

theorem tail_pairs (T : List Nat) (h : Triple (3::5::25::41::T)) :
    T.Pairwise GoodPair := by
  apply List.pairwise_of_forall_sublist
  intro a b hs
  have ht := (hs.cons 41).cons 25
  exact ⟨h 3 a b ((ht.cons 5).cons_cons 3), h 5 a b ((ht.cons_cons 5).cons 3)⟩

theorem all_right_pairs (T : List Nat) (a : Nat) (S : List Nat)
    (p : (a :: S).Perm T) (h : Triple (3 :: 5 :: 25 :: 41 :: T)) :
    ∀ m ∈ S, 5 ≤ pc 8 (3 ||| a ||| m) ∧ 5 ≤ pc 8 (5 ||| a ||| m) := by
  have symm : ∀ {x y}, GoodPair x y → GoodPair y x := by
    intro x y hxy
    unfold GoodPair at *
    rw [Nat.or_assoc, Nat.or_comm y x, ← Nat.or_assoc, Nat.or_assoc 5, Nat.or_comm y x, ← Nat.or_assoc]
    exact hxy
  exact (List.pairwise_cons.mp ((p.pairwise_iff symm).mpr (tail_pairs T h))).1

-- Specialized interface for rows of the first color. The stronger lemma
-- above works for all colors, without the byte and weight conditions.
theorem right_pairs (T : List Nat) (a : Nat) (S : List Nat)
    (p : (a :: S).Perm T) (h : Triple (3 :: 5 :: 25 :: 41 :: T))
    (types : ∀ m ∈ T, m < 256 ∧ pc 8 m = 3 ∧ 5 ≤ pc 8 (3 ||| 5 ||| m) ∧ DM.bit m 6 + DM.bit m 7 = 1)
    (ha : a ∈ [73,81,97,137,145,161]) :
    ∀ m ∈ S, 5 ≤ pc 8 (3 ||| a ||| m) ∧ 5 ≤ pc 8 (5 ||| a ||| m) := by
  have _ := types
  have _ := ha
  exact all_right_pairs T a S p h

theorem no_dup_color (T : List Nat) (h : Triple (3::5::25::41::T)) (b : Nat)
    (hb : b ∈ [74,76,82,84,98,100,138,140,146,148,162,164]) : T.count b ≤ 1 := by
  have forbidden : ∀ y ∈ [74,76,82,84,98,100,138,140,146,148,162,164], ¬ GoodPair y y :=
    by unfold GoodPair; decide +kernel
  apply Nat.le_of_not_gt
  intro dbl
  have sl : (List.replicate 2 b).Sublist T := List.replicate_sublist_iff.mpr dbl
  exact forbidden b hb ((tail_pairs T h).forall_sublist (show [b,b].Sublist T from sl))

end Phase73
