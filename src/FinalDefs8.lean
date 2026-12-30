module
public import Order8
@[expose] public section


namespace EightB
def EndOK (W : List Nat) (k : Nat) : Prop :=
  ∃ V Q : List Nat, V.Perm W ∧ Q.Perm (List.range 10) ∧ (k,V.map (remask Q)) ∈ MasksTail.listed
def DoneAt (S : List Nat) : Prop :=
  ∀ Z k, Valid (S++Z) k → Sorted (S++Z) → (∀ m ∈ Z, 5 ≤ pc m) → EndOK (S++Z) k
end EightB
