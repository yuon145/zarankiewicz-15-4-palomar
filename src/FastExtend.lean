module
public import Table
public import BitsFold
public import FastGo
@[expose] public section


/-! A bit-parallel refiner of the exterior search. Bit m means that column m
    is eligible. Filtering by the current lower bound applies only to the
    loop that chooses the next column, never to all future columns. -/
namespace Phase72
open Z15Review71

def fastInit (P : List Nat) : Nat :=
  foldTriples (fun a b c => okBits (a &&& b &&& c)) P allBits

def fastNext (P : List Nat) (m pool : Nat) : Nat :=
  foldPairs (fun a b => okBits (a &&& b &&& m)) P (pool &&& orderBits m)

def fastExt : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, need => decide (need = 0)
  | n+1, P, pool, need =>
    anyBits (fun m => fastExt n (P ++ [m]) (fastNext P m pool) (need - pc14 m))
      (pool &&& heavyBits ((need + n) / (n+1)))

def fastExtend (n : Nat) (P : List Nat) (need : Nat) : Bool :=
  fastExt n P (fastInit P) need

theorem fastInit_spec (P : List Nat) (m : Nat) :
    (fastInit P).testBit m = true ↔ m ∈ colPool.filter (compatible P) := by
  simp only [fastInit,foldTriples_spec,all_spec,ok_spec,List.mem_filter,compatible_iff]
  by_cases h : m ∈ colPool <;> simp [h]

theorem fastNext_spec (P L : List Nat) (m pool : Nat) (sub : L ⊆ colPool)
    (e : ∀ j, pool.testBit j = true ↔ j ∈ L) (d : Nat) :
    (fastNext P m pool).testBit d = true ↔ d ∈ afterCol P m L := by
  simp only [fastNext,foldPairs_spec,Nat.testBit_and,Bool.and_eq_true,e,order_spec,
    ok_spec,afterCol_iff]
  by_cases h : d ∈ L
  · simp [h,sub h]
  · simp [h]

theorem heavy_round (need n w : Nat) :
    (need + n) / (n + 1) ≤ w ↔ need ≤ w * (n + 1) := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.succ_pos n), Nat.succ_mul]
  change need + n < w * (n+1) + (n+1) ↔ need ≤ w * (n+1)
  omega

theorem fastExt_eq (n : Nat) (P L : List Nat) (pool need : Nat) (sub : L ⊆ colPool)
    (e : ∀ j, pool.testBit j = true ↔ j ∈ L) :
    fastExt n P pool need = extendReady n P L need := by
  induction n generalizing P L pool need with
  | zero => rfl
  | succ n ih =>
    rw [fastExt,extendReady,Bool.eq_iff_iff,anyBits_spec,List.any_eq_true]
    have step : ∀ m, fastExt n (P ++ [m]) (fastNext P m pool) (need - pc14 m) =
        extendReady n (P ++ [m]) (afterCol P m L) (need - pc 14 m) := by
      intro m
      rw [pc14_eq]
      exact ih _ _ _ _ (fun _ hd => sub (List.mem_filter.mp hd).1) (fastNext_spec P L m pool sub e)
    simp only [Nat.testBit_and,Bool.and_eq_true,e,heavy_spec,heavy_round,step,decide_eq_true_eq]
    constructor
    · rintro ⟨m,⟨mem,_,big⟩,hit⟩
      exact ⟨m,mem,big,hit⟩
    · rintro ⟨m,mem,big,hit⟩
      exact ⟨m,⟨mem,sub mem,big⟩,hit⟩

theorem fastExtend_eq (n : Nat) (P : List Nat) (need : Nat) :
    fastExtend n P need = extend n P colPool need :=
  fastExt_eq _ _ _ _ _ List.filter_sublist.subset (fastInit_spec P)

end Phase72
