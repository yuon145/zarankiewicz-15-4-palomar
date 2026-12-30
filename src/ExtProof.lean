module
public import Ext73
@[expose] public section


/-! Exterior evaluator using kernel-reducible bit sets in place of
arbitrary large arrays. The family of masks selected is unchanged. -/
namespace Review73
open Phase72 Z15Review71

theorem init_spec (P : List Nat) (m : Nat) :
    (initial P).testBit m = true ↔ m ∈ colPool.filter (compatible P) := by
  simp only [initial,foldTriples_spec,atLeast,belowFour,band_hi,band_lt,List.mem_filter,
    compatible_iff,mem_colPool,Nat.lt_succ_iff]
  by_cases h : m ≤ 16383 <;> simp [h]

theorem order_spec73 (m d : Nat) (hm : m < 16384) (hd : d < 16384) :
    (orderFilter m).testBit d = true ↔ colKey m ≤ colKey d := by
  simp only [orderFilter,lessThan,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,
    band_lo,colKey_le hm hd]
  by_cases l : m ≤ d
  · rw [Nat.add_sub_of_le l]; omega
  · simp [hd,show ¬d ≥ m from l]

theorem next_spec (P L : List Nat) (m pool : Nat) (hm : m ∈ L) (sub : L ⊆ colPool)
    (e : ∀ j, pool.testBit j = true ↔ j ∈ L) (d : Nat) :
    (Review73.next P m pool).testBit d = true ↔ d ∈ afterCol P m L := by
  simp only [Review73.next,foldPairs_spec,Nat.testBit_and,Bool.and_eq_true,e,
    belowFour,band_lt,afterCol_iff,Nat.lt_succ_iff]
  by_cases hd : d ∈ L
  · have lt := ((mem_colPool _).mp (sub hd)).1
    rw [order_spec73 m d ((mem_colPool _).mp (sub hm)).1 lt]
    simp [show d ≤ 16383 by omega,hd]
  · simp [hd]

theorem checkExt_eq (n : Nat) (P L : List Nat) (pool need : Nat) (sub : L ⊆ colPool)
    (e : ∀ j, pool.testBit j = true ↔ j ∈ L) :
    checkExt n P pool need = extendReady n P L need := by
  induction n generalizing P L pool need with
  | zero => rfl
  | succ n ih =>
    rw [checkExt,extendReady,Bool.eq_iff_iff,anyBits_spec,List.any_eq_true]
    have step (m : Nat) (hm : m ∈ L) :
        checkExt n (P ++ [m]) (Review73.next P m pool) (need - pc 14 m) =
        extendReady n (P ++ [m]) (afterCol P m L) (need - pc 14 m) :=
      ih _ _ _ _ (fun _ hd => sub (List.mem_filter.mp hd).1) (next_spec P L m pool hm sub e)
    simp only [Nat.testBit_and,Bool.and_eq_true,e,atLeast,band_hi,heavy_round,decide_eq_true_eq]
    constructor
    · rintro ⟨m,⟨mem,_,big⟩,hit⟩
      exact ⟨m,mem,big,(step m mem).symm ▸ hit⟩
    · rintro ⟨m,mem,big,hit⟩
      exact ⟨m,⟨mem,((mem_colPool _).mp (sub mem)).1,big⟩,(step m mem) ▸ hit⟩

theorem closeTest_eq (U : List Nat) : closeTest U = fastFinish U := by
  rw [fastFinish_eq]
  exact checkExt_eq _ _ _ _ _ List.filter_sublist.subset (init_spec _)

end Review73
#print axioms Review73.closeTest_eq
