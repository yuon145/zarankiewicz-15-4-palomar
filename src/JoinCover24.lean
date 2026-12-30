module
public import GlueAll0
public import GlueAll1
public import GlueAll2
public import GlueAll3
public import CompleteZ0
public import CompleteZ1
public import CompleteZ2
public import CompleteZ3
public import Sides24
public import Raw24
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Phase72.DM Z15Review71
set_option maxRecDepth 120000
set_option maxHeartbeats 60000000

theorem exact_split :
    families0 ++ families1 ++ families2 ++ families3 = raw24 := by
  apply beq_iff_eq.mp
  decide +kernel

theorem raw_cover (T : List Nat) (opt : Optimal (3::5::24::T))
    (h : go (fun l => decide (l = 3::5::24::T)) 14 [] rowPool 40 = true) :
    3::5::24::T ∈ raw24 := by
  obtain ⟨P,X,Y,Z,e,shape,x,y,z,budget,size⟩ := pieces24 T opt h
  have lo := (total24 T opt h).1
  have hi := high24 T h
  obtain ⟨len,_,_,cap,_,_⟩ := from_root _ h
  rw [e] at h opt lo hi len cap ⊢
  have via (K : Keys) (Q : List Nat) (A B : Pool)
      (domain : Eligible P Q) (ok : examine24 K (P.length-2) (P.length-2) 1 [] Q = true)
      (p : ∀ m ∈ P, pc 8 m = 2) (xy : X ∈ A ∧ Y ∈ B) :
      P++X++Y++Z ∈ join24 K P B A := by
    have a : ∀ m ∈ X, pc 8 m = 3 := fun m hm => (x m hm).1
    have b : ∀ m ∈ Y, pc 8 m = 3 := fun m hm => (y m hm).1
    have c := cover_suffix P X Y Z Q K domain ok h lo hi p a b z budget size
    exact glue24 P X Y Z K A B xy.1 xy.2 c p a b z size len cap
  rw [← exact_split,List.mem_append,List.mem_append,List.mem_append,
      ← link0,← link1,← link2,← link3]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with rfl|rfl|rfl|rfl
  · exact .inl (.inl (.inl (via _ _ _ _ domain0 completeZ0 (by decide) (sides0 X Y Z opt h x y))))
  · exact .inl (.inl (.inr (via _ _ _ _ domain1 completeZ1 (by decide) (sides1 X Y Z opt h x y))))
  · exact .inl (.inr (via _ _ _ _ domain2 completeZ2 (by decide) (sides2 X Y Z opt h x y)))
  · exact .inr (via _ _ _ _ domain3 completeZ3 (by decide) (sides3 X Y Z opt h x y))
end Phase75
#print axioms Phase75.raw_cover
