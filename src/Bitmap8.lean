module
public import Six8
public import Table8
@[expose] public section


namespace EightB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem fast_correct : ∀ i : Fin 1024, ok7 i.val = quick 4 i.val 7 := by decide +kernel

theorem table_correct (i : Fin 1024) : ok7 i.val = paint 10 i.val 7 :=
  (fast_correct i).trans (quick_eq 4 i.val 7 (by decide) (by decide) i.isLt)

theorem or_lt8 {x y : Nat} (hx : x < 1024) (hy : y < 1024) : x ||| y < 1024 :=
  Nat.or_lt_two_pow (n:=10) hx hy

theorem ok7_iff (x y : Nat) (hx : x < 1024) (hy : y < 1024) :
    (ok7 x).testBit y = true ↔ 7 ≤ pc (x ||| y) := by
  have t : ok7 x = paint 10 x 7 := table_correct ⟨x,hx⟩
  rw [t,pc_eq10 _ (or_lt8 hx hy)]
  exact paint_correct _ _ _ _ hy

theorem sub6 (x y : Nat) (hx : x < 1024) (hy : y < 1024) (w : pc x = 6)
    (h : (ok7 x).testBit y = false) : x ||| y = x := by
  have small : pc (x ||| y) ≤ pc x := by
    have aux := ok7_iff x y hx hy
    simp only [h, Bool.false_eq_true, false_iff] at aux
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases j : i < 14
  · exact bits_or_eq x y 14 small i j
  · have lb : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (or_lt8 hx hy) lb),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx lb)]
end EightB
