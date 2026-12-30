module
public import TailJoin8
public import DataTerminal10
public import Checkterminal10s0
public import Checkterminal10s1
public import Checkterminal10s2
@[expose] public section


namespace EightB.Tail
theorem validTerminal10
    (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ terminal10, DoneAt S :=
  cat (batch_ok table mapOk verified10s0) (
    cat (batch_ok table mapOk verified10s1) (
    cat (batch_ok table mapOk verified10s2) (
    empty)))
end EightB.Tail
