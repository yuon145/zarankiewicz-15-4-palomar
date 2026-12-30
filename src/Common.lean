module
public import Z15
@[expose] public section


namespace Deletion

def HasRect {n : Nat} (M : Fin n → Fin n → Bool) : Prop :=
  ∃ R C : List (Fin n), R.Nodup ∧ C.Nodup ∧ R.length = 4 ∧ C.length = 4 ∧
    ∀ r ∈ R, ∀ c ∈ C, M r c = true

def rawWeight {n : Nat} (M : Fin n → Fin n → Bool) :=
  ((List.finRange n).map fun r =>
    ((List.finRange n).map fun c => if M r c then 1 else 0).sum).sum

def Bound (n k : Nat) := ∀ M : Fin n → Fin n → Bool, ¬ HasRect M → rawWeight M ≤ k

end Deletion
