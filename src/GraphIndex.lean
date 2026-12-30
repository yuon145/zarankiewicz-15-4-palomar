module
public import LiveList
@[expose] public section


namespace Review73
set_option maxRecDepth 30000

def chunk : Nat → List (List Nat)
  | 0 => live1216
  | k+1 => (chunk k).drop 32

def lookup1216 (i : Nat) :=
  (chunk (i/32))[i%32]?.getD [3,5,25,41,50,52,73,82,84,138,140,162,196,224]

theorem lookup_mem (i : Nat) : lookup1216 i ∈ live1216 := by
  have sub (k : Nat) : (chunk k).Sublist live1216 := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact (List.drop_sublist 32 _).trans ih
  unfold lookup1216
  cases e : (chunk (i/32))[i%32]? with
  | none => exact List.mem_cons_self
  | some x => exact (sub _).subset (List.mem_of_getElem? e)

end Review73
