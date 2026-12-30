module
public import TailLeaf8
public import Table8
@[expose] public section


/-! Certificates enumerate the admissible next high-deficit row values.
For each value one must supply another certificate for the extended prefix.
At length fourteen the independent weak-row and column tests apply, and
all survivors must explicitly occur in the shared mapping list. -/
namespace EightB.Tail

def withRow (a : Nat) : List Nat → Nat → Nat
  | [], d => d
  | b::T, d => withRow a T (d &&& ok7 (a ||| b))

def pairs : List Nat → Nat → Nat
  | [], d => d
  | a::T, d => pairs T (withRow a T d)

def choices (S : List Nat) (n : Nat) : Nat :=
  let first := guardCols S n (List.range 10) (fullness S n)
  if first == 0 then 0 else pairs S first

def mark : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| mark xs

inductive Cert where
  | node (xs : List (Nat × Cert))

def lastRows (xs : List Nat) : Cert := .node (xs.map (fun x => (x, .node [])))

def check : Nat → List Nat → Cert → Bool
  | 0, S, _ => leaf S
  | n+1, S, .node xs =>
    (choices S (n+1) == mark (xs.map Prod.fst)) &&
    xs.all (fun z => check n (S++[z.1]) z.2)

def batch : List (List Nat) → List Cert → Bool
  | [], [] => true
  | S::T, t::ts => check (14-S.length) S t && batch T ts
  | _, _ => false

end EightB.Tail
