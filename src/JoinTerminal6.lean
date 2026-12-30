module
public import TailJoin8
public import DataTerminal6
public import Checkterminal6s0
@[expose] public section


namespace EightB.Tail
theorem validTerminal6
    (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ terminal6, DoneAt S :=
  cat (batch_ok table mapOk verified6s0) (
    empty)
end EightB.Tail
