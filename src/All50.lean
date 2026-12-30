module
public import Leaf00
public import Leaf01
public import Leaf02
public import Leaf03
public import Leaf04
public import Leaf05
public import Leaf06
public import Leaf07
public import Leaf08
public import Leaf09
public import Leaf10
public import Leaf11
public import Leaf12
public import Leaf13
public import Leaf14
public import Leaf15
public import Leaf16
public import Leaf17
public import Leaf18
public import Leaf19
public import Leaf20
public import Leaf21
public import Leaf22
public import Leaf23
public import Leaf24
@[expose] public section

namespace MasksTail
def listed : List (Nat × List Nat) := (data00 ++ data01 ++ data02 ++ data03 ++ data04 ++ data05 ++ data06 ++ data07 ++ data08 ++ data09 ++ data10 ++ data11 ++ data12 ++ data13 ++ data14 ++ data15 ++ data16 ++ data17 ++ data18 ++ data19 ++ data20 ++ data21 ++ data22 ++ data23 ++ data24)
theorem count50 : listed.length = 50 := by decide +kernel
theorem closed : (listed.all fun t => !(accepts t.1 t.2)) = true := by
  unfold listed
  simp only [List.all_append,check00,check01,check02,check03,check04,check05,check06,check07,check08,check09,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,Bool.and_self]
theorem each_false (k : Nat) (D : List Nat) (mem : (k,D) ∈ listed) : accepts k D = false := by
  have h := List.all_eq_true.mp closed (k,D) mem
  simpa using h
end MasksTail
#print axioms MasksTail.each_false
