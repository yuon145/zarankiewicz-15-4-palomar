module
public import TailJoin8
public import DataTerminal11
@[expose] public section


namespace EightB.Tail
theorem validTerminal11
    (_table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (_mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ terminal11, DoneAt S :=
  empty
end EightB.Tail
