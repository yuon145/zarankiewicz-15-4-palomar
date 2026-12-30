module
public import NineCanon
@[expose] public section

namespace Nine.Wide
structure Valid (W : List Nat) : Prop where
  len : W.length = 14
  bd : ∀ m ∈ W, m < 2048
  wt : ∀ m ∈ W, 1 ≤ pc m ∧ pc m ≤ 6
  pair : ∀ x y, [x,y].Sublist W → 5 ≤ pc (x ||| y)
  triple : ∀ x y z, [x,y,z].Sublist W → 8 ≤ pc (x ||| y ||| z)
  sum : cost W ≤ 60
  cols : ∀ j : Nat, j < 11 → 2 ≤ holes W j ∧ holes W j ≤ 6
end Nine.Wide
