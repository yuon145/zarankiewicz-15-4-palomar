module
public import Tail00
public import Tail01
public import Tail02
public import Tail03
public import Tail04
public import Tail05
public import Tail06
public import Tail07
public import Tail08
public import Tail09
public import Tail10
public import Tail11
public import Tail12
public import Tail13
public import Tail14
public import Tail15
public import Tail16
public import Tail17
public import Tail18
@[expose] public section

namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem unroll21 (f : Nat → List (List Nat)) :
    tailDom21.flatMap f = f 133 ++ f 134 ++ f 137 ++ f 138 ++ f 145 ++ f 146 ++ f 148 ++ f 152 ++ f 161 ++ f 162 ++ f 164 ++ f 168 ++ f 176 ++ f 193 ++ f 194 ++ f 196 ++ f 200 ++ f 208 ++ f 224 := by
  simp only [tailDom21,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem tail_full21 : tailDom21.flatMap tailPart21 = tails21 := by
  rw [unroll21]
  simp only [tailCheck0,tailCheck1,tailCheck2,tailCheck3,tailCheck4,tailCheck5,tailCheck6,tailCheck7,tailCheck8,tailCheck9,tailCheck10,tailCheck11,tailCheck12,tailCheck13,tailCheck14,tailCheck15,tailCheck16,tailCheck17,tailCheck18,tails21]

theorem tails_mem (Y : List Nat) (len : Y.length = 5)
    (ok : ∀ m ∈ Y, 128 ≤ m ∧ m < 256 ∧ pc 8 m = 3 ∧ m ∉ doubles21)
    (ord : Y.Pairwise (· ≤ ·)) (tr : Triple ([3,12,21] ++ Y)) :
    Y ∈ tails21 := by
  rw [← tail_full21]
  exact tailParts21 Y len ok ord tr

theorem tail_length21 : tails21.length = 3519 := by
  simp only [tails21,List.length_append]
  decide +kernel

end Review74
#check @Review74.tails_mem
#print axioms Review74.tails_mem
#print axioms Review74.tail_length21
