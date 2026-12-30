module
public import TailJoin8
public import DataTerminal0
public import Checkterminal0s0
public import Checkterminal0s1
public import Checkterminal0s2
public import Checkterminal0s3
@[expose] public section


namespace EightB.Tail
theorem validTerminal0
    (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ terminal0, DoneAt S :=
  cat (batch_ok table mapOk verified0s0) (
    cat (batch_ok table mapOk verified0s1) (
    cat (batch_ok table mapOk verified0s2) (
    cat (batch_ok table mapOk verified0s3) (
    empty))))
end EightB.Tail
