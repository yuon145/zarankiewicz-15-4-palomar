module
public import TailProof8
@[expose] public section


namespace EightB.Tail

theorem empty : ∀ S ∈ ([] : List (List (List Nat))).flatten, DoneAt S := by simp

theorem cat {W : List (List Nat)} {T : List (List (List Nat))}
    (a : ∀ S ∈ W, DoneAt S) (b : ∀ S ∈ T.flatten, DoneAt S) :
    ∀ S ∈ (W::T).flatten, DoneAt S := by
  intro S hs
  rw [List.flatten_cons,List.mem_append] at hs
  exact hs.elim (a S) (b S)

end EightB.Tail
