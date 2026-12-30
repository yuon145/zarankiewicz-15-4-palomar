module
public import ColorDefs8
public import Prune8
public import FinalDefs8
@[expose] public section


namespace EightB

def Complete (W : List Nat) (D need : Nat) : Prop :=
  ∀ X Z k, Valid (W++X++Z) k → Optimal (W++X++Z) → Sorted (W++X++Z) →
    (∀ m ∈ X, pc m = 4) → (∀ m ∈ Z, 5 ≤ pc m) → need ≤ X.length →
    (∀ m ∈ X, D.testBit m = true) → EndOK (W++X++Z) k

inductive Tree8 where
  | bad (V Q : List Nat)
  | cut (W : List Nat) (D need : Nat)
  | step (kids : List (Nat × Tree8)) (colors : List (Nat × Nat))

def limit8 : List Nat → Nat → Nat → Nat
  | [], _, d => d
  | w::W, x, d => limit8 W x (d &&& ok7 (w ||| x))

def down8 (W : List Nat) (D x : Nat) := limit8 W x (D &&& (2^x-1))

def restTest8 (W : List Nat) (need : Nat) (colors : List (Nat × Nat)) :
    Nat → List Nat → Bool
  | D, [] => (D == 0) || (decide (colors.length < need) && paint8 W D colors)
  | D, m::ms => ((D &&& (2^(m+1)-1)) == D) && restTest8 W need colors (D &&& (2^m-1)) ms

def check8 : Nat → List Nat → Nat → Nat → Tree8 → Bool
  | 0,_,_,_,_ => false
  | n+1,W,D,need,t =>
    match t with
    | .bad V Q => shrink8 W V Q
    | .cut U E r => W == U && D == E && need == r
    | .step kids colors =>
      (W.length == 14) ||
        (restTest8 W need colors D (kids.map Prod.fst) &&
          kids.all (fun a => check8 n (W++[a.1]) (down8 W D a.1) (need-1) a.2))

def tasks8 : Nat → Tree8 → List (List Nat × Nat × Nat)
  | 0,_ => []
  | n+1,t =>
    match t with
    | .cut W D need => [(W,D,need)]
    | .bad _ _ => []
    | .step kids _ => kids.flatMap (fun a => tasks8 n a.2)

def leaves8 : Nat → List Nat → Nat → Tree8 → List (List Nat)
  | 0,_,_,_ => []
  | n+1,W,need,t =>
    match t with
    | .step kids _ =>
      let ts := kids.flatMap (fun a => leaves8 n (W++[a.1]) (need-1) a.2)
      if need = 0 then W::ts else ts
    | _ => []
end EightB
