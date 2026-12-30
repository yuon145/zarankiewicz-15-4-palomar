module
public import Facts21
@[expose] public section


namespace Review74
open Phase72 Phase73 Z15Review71 Phase72.DM

def codeCell21 (m : Nat) : Nat := sm (List.range 7) (fun j => 16^j * bit m j)
def code21 (L : List Nat) : Nat := sm L codeCell21

theorem code_full21 (P T : List Nat)
    (h : ∀ j, j < 8 → countCol (P ++ T) j = 5) :
    0x5555555 - code21 P = code21 T := by
  have tot : code21 (P ++ T) = 0x5555555 := by
    unfold code21 codeCell21
    rw [sm_swap (P ++ T) (List.range 7) (fun m j => 16^j * bit m j)]
    have e : sm (List.range 7) (fun j => 16^j * 5) = 0x5555555 := by decide +kernel
    rw [← e]
    apply sm_congr
    intro j hj
    rw [sm_mul,← countCol_sum,h j (by have := List.mem_range.mp hj; omega)]
  unfold code21 at *
  rw [sm_append] at tot
  omega
end Review74
#print axioms Review74.code_full21
