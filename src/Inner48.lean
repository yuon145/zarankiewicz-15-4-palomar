module
public import Full48_0
public import Full48_1
public import Transfer48
public import Screen48
public import Force48
@[expose] public section

namespace Review75
open Phase72 Phase73 Review72

theorem raw_cover48 (T : List Nat) (opt : Optimal (3::12::48::T))
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true) :
    3::12::48::T ∈ raw48 :=
  (transfer48 T opt h).elim (fun a => whole0 a) (fun b => whole1 b)

theorem covered48 (T : List Nat) (opt : Optimal (3::12::48::T))
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true) :
    3::12::48::T ∈ Exterior48.least48 := by
  obtain ⟨_,_,_,_,_,tr⟩ := from_root _ h
  exact screen48 _ (raw_cover48 T opt h) tr opt

end Review75
#print axioms Review75.covered48
