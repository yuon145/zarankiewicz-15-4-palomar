module
public import Structure48
public import ZTable48_0
public import ZTable48_1
public import Sides48
@[expose] public section

namespace Review75
open Phase72 Phase73 Review72 Phase72.DM Z15Review71 Phase75
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem transfer48 (T : List Nat) (opt : Optimal (3::12::48::T))
    (h : go (fun l => decide (l = 3::12::48::T)) 14 [] rowPool 40 = true) :
    3::12::48::T ∈ join24 find48_0 [3,12,48] Y0 X0 ∨
    3::12::48::T ∈ join24 find48_1 [3,12,48,192] Y1 X1 := by
  obtain ⟨P,X,Y,Z,e,shape,x,y,z,budget,size⟩ := pieces48 T opt h
  obtain ⟨len,_,_,cap,_,_⟩ := from_root _ h
  rw [e] at h opt len cap ⊢
  have low : 2 ≤ P.length := (by decide : ∀ p ∈ [[3,12,48],[3,12,48,192]], 2 ≤ p.length) P shape
  have high : P.length ≤ 4 := (by decide : ∀ p ∈ [[3,12,48],[3,12,48,192]], p.length ≤ 4) P shape
  have via (K : Keys) (Q : List Nat) (A B : Pool)
      (domain : Eligible48 P Q) (ok : examine24 K (P.length-2) (P.length-2) 6 [] Q = true)
      (p : ∀ m ∈ P, pc 8 m = 2) (xy : X ∈ A ∧ Y ∈ B) :
      P ++ X ++ Y ++ Z ∈ join24 K P B A := by
    have a : ∀ m ∈ X, pc 8 m = 3 := fun m hm => (x m hm).1
    have b : ∀ m ∈ Y, pc 8 m = 3 := fun m hm => (y m hm).1
    have c := cover_suffix48 P X Y Z Q K domain ok h low high z budget size
    exact glue24 P X Y Z K A B xy.1 xy.2 c p a b z size len cap
  simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with rfl|rfl
  · exact .inl (via _ _ _ _ domain48_0 suffix_lookup0 (by decide) (sides0 X Y Z opt h x y))
  · exact .inr (via _ _ _ _ domain48_1 suffix_lookup1 (by decide) (sides1 X Y Z opt h x y))
end Review75
#print axioms Review75.transfer48
