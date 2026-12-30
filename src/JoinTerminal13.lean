module
public import TailJoin8
public import DataTerminal13
public import Checkterminal13s0
@[expose] public section


namespace EightB.Tail
theorem validTerminal13
    (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ terminal13, DoneAt S :=
  cat (batch_ok table mapOk verified13s0) (
    empty)
end EightB.Tail
