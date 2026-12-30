module
public import ExtProof
@[expose] public section


namespace Review73
open Phase72 Z15Review71

inductive Cert where
  | node (kids : List (Nat × Cert))

def maskSet : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| maskSet xs

def verify : Nat → List Nat → Nat → Nat → Cert → Bool
  | 0, _, _, need, _ => decide (need ≠ 0)
  | n+1, P, pool, need, .node ks =>
    (pool &&& atLeast ((need+n)/(n+1)) == maskSet (ks.map Prod.fst)) &&
      ks.all (fun e => verify n (P ++ [e.1]) (Review73.next P e.1 pool) (need - pc 14 e.1) e.2)

def certified (U P : List Nat) (need : Nat) (t : Cert) : Bool :=
  (front U == P) && (26 + cost 8 U == need) && verify 7 P (initial P) need t

end Review73
