module
public import Sides19
@[expose] public section


/-! Six weighted counts give a necessary arithmetic check. We use only
the forward implication. The argument does not rely on avoiding carries or
on decoding a packed number injectively. -/
namespace Phase74
open Phase72 Phase73 Z15Review71 Phase72.DM

def sigUnit (m : Nat) : Nat := sm (List.range 6) (fun j => 16^j * bit m j)
def sig19 (L : List Nat) : Nat := sm L sigUnit
def total19 : Nat := sm (List.range 6) (fun j => 16^j * 5)

theorem full19 {L : List Nat} (h : ∀ j, j < 8 → countCol L j = 5) :
    sig19 L = total19 := by
  unfold sig19 sigUnit total19
  rw [sm_swap L (List.range 6) (fun m j => 16^j * bit m j)]
  apply sm_congr
  intro j hj
  rw [sm_mul,← countCol_sum,h j (by have := List.mem_range.mp hj; omega)]

def code19 (L : List Nat) := (sig19 L,L)
def tagged19 (L : List (List Nat)) := L.map code19

def accept19 (a b c : Nat × List Nat) : List (List Nat) :=
  if a.1 + b.1 + c.1 == 0x233222 then [head19 ++ (a.2 ++ b.2 ++ c.2)] else []

def batch19 (a : Nat × List Nat) : List (List Nat) :=
  (tagged19 side7).flatMap fun b => (tagged19 side67).flatMap (accept19 a b)
def generated19 := (tagged19 side6).flatMap batch19

theorem included19 {L A B C : List Nat} (g : Split19 L A B C) :
    L ∈ generated19 := by
  obtain ⟨a,b,c⟩ := get_sides g
  have full := full19 g.cap
  rw [g.eq] at full
  have eq : sig19 head19 + (sig19 A + sig19 B + sig19 C) = total19 := by
    unfold sig19 at *
    rw [sm_append,sm_append,sm_append] at full
    exact full
  have tag : sig19 A + sig19 B + sig19 C = 0x233222 := by
    have : sig19 head19 + 0x233222 = total19 := by decide +kernel
    omega
  refine List.mem_flatMap.mpr ⟨code19 A,List.mem_map_of_mem a, List.mem_flatMap.mpr
    ⟨code19 B,List.mem_map_of_mem b,List.mem_flatMap.mpr ⟨code19 C,List.mem_map_of_mem c,?_⟩⟩⟩
  simp only [accept19,code19,tag,BEq.rfl,↓reduceIte]
  exact List.mem_singleton.mpr g.eq

end Phase74
