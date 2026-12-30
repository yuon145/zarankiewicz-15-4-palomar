module
public import Heavy24
@[expose] public section

namespace Phase75
open Phase72 Phase73 Review72 Phase72.DM Z15Review71

def Eligible (P Q : List Nat) : Prop :=
  ∀ m : Fin 256, 4 ≤ pc 8 m.val → pc 8 m.val ≤ P.length+1 → up24 m.val ≤ 1 →
    compatible24 P m.val → m.val ∈ Q

theorem cover_suffix (P X Y Z Q : List Nat) (K : Keys) (domain : Eligible P Q)
    (verified : examine24 K (P.length-2) (P.length-2) 1 [] Q = true)
    (h : go (fun l => decide (l = P++X++Y++Z)) 14 [] rowPool 40 = true)
    (lower : 38 ≤ cost 8 (P++X++Y++Z)) (high : sm (P++X++Y++Z) up24 ≤ 1)
    (p : ∀ m ∈ P, pc 8 m = 2) (x : ∀ m ∈ X, pc 8 m = 3) (y : ∀ m ∈ Y, pc 8 m = 3)
    (z : ∀ m ∈ Z, 4 ≤ pc 8 m) (budget : cost 8 Z + 2 ≤ 3 * Z.length + P.length)
    (size : Z.length + 2 ≤ P.length) : Covers K P.length Z := by
  obtain ⟨len,ord,bd,_,_,tr⟩ := from_root _ h
  have c : ∀ T : List Nat, ∀ a, (∀ m ∈ T, pc 8 m = a) → cost 8 T = T.length * a := by
    intro T a hw
    exact (sm_congr (f := pc 8) (g := fun _ => a) hw).trans (sm_const _ _)
  rw [cost_append,cost_append,cost_append,c P _ p,c X _ x,c Y _ y] at lower
  rw [sm_append] at high
  simp only [List.length_append] at len
  have inside : Z ⊆ Q := by
    intro m hm
    have w := (cost_lower 8 4 Z z).2 m hm
    have nn := List.length_pos_of_mem hm
    have up : up24 m ≤ 1 := by
      obtain ⟨a,b,e⟩ := List.append_of_mem hm
      rw [e,sm_append a,sm_cons] at high
      omega
    have b := bd m ((List.sublist_append_right _ _).subset hm)
    refine domain ⟨m,b⟩ (z _ hm) (by dsimp;omega) up ?_
    apply compatible_prefix
    intro a b ab
    have below := (ab.trans (List.sublist_append_left P X)).trans (List.sublist_append_left _ Y)
    exact tr a b m (below.append (List.singleton_sublist.mpr hm))
  have good : Prepared (P.length-2) 1 Z Q :=
    ⟨inside,rowSorted_suffix ord,z,by omega,by omega⟩
  have e := examine_sound K (P.length-2) _ _ _ [] Z Q verified
    (by omega) (by simp [cost]) (by omega) (by simp only [List.nil_append]; omega) good
  rw [show P.length-2+2=P.length by omega,List.nil_append] at e
  exact e

end Phase75
#print axioms Phase75.cover_suffix
