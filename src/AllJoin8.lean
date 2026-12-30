module
public import FinalData8
public import JoinTerminal0
public import JoinTerminal1
public import JoinTerminal2
public import JoinTerminal3
public import JoinTerminal4
public import JoinTerminal5
public import JoinTerminal6
public import JoinTerminal7
public import JoinTerminal8
public import JoinTerminal9
public import JoinTerminal10
public import JoinTerminal11
public import JoinTerminal12
public import JoinTerminal13
@[expose] public section


namespace EightB.Tail
theorem joined
    (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
      ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
    (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ finals, DoneAt S :=
  cat (validTerminal0 table mapOk) (
    cat (validTerminal1 table mapOk) (
    cat (validTerminal2 table mapOk) (
    cat (validTerminal3 table mapOk) (
    cat (validTerminal4 table mapOk) (
    cat (validTerminal5 table mapOk) (
    cat (validTerminal6 table mapOk) (
    cat (validTerminal7 table mapOk) (
    cat (validTerminal8 table mapOk) (
    cat (validTerminal9 table mapOk) (
    cat (validTerminal10 table mapOk) (
    cat (validTerminal11 table mapOk) (
    cat (validTerminal12 table mapOk) (
    cat (validTerminal13 table mapOk) (
    empty))))))))))))))
end EightB.Tail
