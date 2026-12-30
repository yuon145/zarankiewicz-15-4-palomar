module
public import TailJoin8
public import DataTerminal12
public import Checkterminal12s0
@[expose] public section


namespace EightB.Tail
theorem validTerminal12
    (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ terminal12, DoneAt S :=
  cat (batch_ok table mapOk verified12s0) (
    empty)
end EightB.Tail
