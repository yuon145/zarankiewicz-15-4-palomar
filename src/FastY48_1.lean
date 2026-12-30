module
public import Pre48_1_0
public import Pre48_1_1
public import Pre48_1_2
public import Pre48_1_3
public import Pre48_1_4
public import Pre48_1_5
public import Pre48_1_6
public import Pre48_1_7
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
noncomputable def pSet1 : Nat → Tagged
  | 0 => pSet1_0
  | 1 => pSet1_1
  | 2 => pSet1_2
  | 3 => pSet1_3
  | 4 => pSet1_4
  | 5 => pSet1_5
  | 6 => pSet1_6
  | 7 => pSet1_7
  | _ => []
theorem eqPack1 (K : Keys) :
    join24 K [3,12,48,192] Y1 X1 = indexed48 K [3,12,48,192] pSet1 X1 := by
  apply repack48
  · decide +kernel
  · intro n
    have test : ∀ x : Fin 8, x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by decide
    rcases test n with h|h|h|h|h|h|h|h <;> rw [h]
    · exact pre1_0
    · exact pre1_1
    · exact pre1_2
    · exact pre1_3
    · exact pre1_4
    · exact pre1_5
    · exact pre1_6
    · exact pre1_7
end Review75
