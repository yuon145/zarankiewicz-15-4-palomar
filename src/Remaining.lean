module
public import Census73
public import Listed
@[expose] public section

namespace Review73
open Phase73 Phase72

def residual : List (List Nat) := [[3, 5, 24, 40], [3, 5, 24, 41], [3, 5, 24, 42], [3, 5, 24, 56], [3, 5, 24, 96], [3, 5, 24, 97], [3, 5, 24, 98], [3, 5, 24, 104], [3, 5, 24, 224], [3, 12, 19, 28], [3, 12, 19, 37], [3, 12, 19, 44], [3, 12, 19, 52], [3, 12, 19, 97], [3, 12, 19, 100], [3, 12, 19, 112], [3, 12, 19, 224], [3, 12, 21, 26], [3, 12, 21, 37], [3, 12, 21, 38], [3, 12, 21, 42], [3, 12, 21, 49], [3, 12, 21, 50], [3, 12, 21, 97], [3, 12, 21, 98], [3, 12, 21, 112], [3, 12, 21, 224], [3, 12, 48, 21], [3, 12, 48, 67], [3, 12, 48, 69], [3, 12, 48, 192], [3, 12, 48, 193]]

theorem residual_eq : fromOthers = residual ∧ residual.Nodup ∧ residual.length = 32 := by
  unfold fromOthers keep72
  rw [reference_eq]
  decide +kernel

theorem breakdown : (residual.filter fun p => p.take 3 == [3, 5, 24]).length = 9 ∧
    (residual.filter fun p => p.take 3 == [3, 12, 19]).length = 8 ∧
    (residual.filter fun p => p.take 3 == [3, 12, 21]).length = 10 ∧
    (residual.filter fun p => p.take 3 == [3, 12, 48]).length = 5 := by decide +kernel

def sixthNumber (f : Nat) := (listed.filter fun p => p[5]? == some f).length
theorem witness_tally :
    sixthNumber 52 = 26 ∧ sixthNumber 74 = 21 ∧ sixthNumber 76 = 1 := by decide +kernel

end Review73
#check @Review73.breakdown
#print axioms Review73.residual_eq
#print axioms Review73.breakdown
#print axioms Review73.witness_tally
