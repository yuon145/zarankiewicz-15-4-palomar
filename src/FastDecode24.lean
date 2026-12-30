module
public import Lean.Elab.Term
public meta import Lean.Elab.Term
@[expose] public section

open Lean Elab Term
elab "word24% " n:num : term => do
  let word := n.getNat
  let mut result := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  let cons := mkApp (mkConst ``List.cons [.zero]) (mkConst ``Nat)
  for i in [:14] do
    let val := (word >>> (8*(13-i))) % 256
    result := mkApp2 cons (mkRawNatLit val) result
  return result
