module
public import Pre48_0_0
public import Pre48_0_1
public import Pre48_0_2
public import Pre48_0_3
public import Pre48_0_4
public import Pre48_0_5
public import Pre48_0_6
public import Pre48_0_7
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 55000000
noncomputable def pSet0 : Nat → Tagged
  | 0 => pSet0_0
  | 1 => pSet0_1
  | 2 => pSet0_2
  | 3 => pSet0_3
  | 4 => pSet0_4
  | 5 => pSet0_5
  | 6 => pSet0_6
  | 7 => pSet0_7
  | _ => []
theorem eqPack0 (K : Keys) :
    join24 K [3,12,48] Y0 X0 = indexed48 K [3,12,48] pSet0 X0 := by
  apply repack48
  · decide +kernel
  · intro n
    have test : ∀ x : Fin 8, x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by decide
    rcases test n with h|h|h|h|h|h|h|h <;> rw [h]
    · exact pre0_0
    · exact pre0_1
    · exact pre0_2
    · exact pre0_3
    · exact pre0_4
    · exact pre0_5
    · exact pre0_6
    · exact pre0_7
end Review75
