module
public import Heavy24
@[expose] public section

namespace Review75
open Phase72 Phase73 Review72 Phase72.DM Z15Review71 Phase75

/- No bound specific to the overlapping pair family is used here. Each
row contributes at most 3 to up24 simply because there are five bits. -/
theorem cheap_high48 (m : Nat) (h : m < 256) : up24 m ≤ 3 :=
  (by decide +kernel : ∀ a : Fin 256, up24 a.val ≤ 3) ⟨m,h⟩

def Eligible48 (P Q : List Nat) : Prop :=
  ∀ m : Fin 256, 4 ≤ pc 8 m.val → pc 8 m.val ≤ P.length+1 →
    compatible24 P m.val → m.val ∈ Q

theorem cover_suffix48 (P X Y Z Q : List Nat) (K : Keys) (domain : Eligible48 P Q)
    (verified : examine24 K (P.length-2) (P.length-2) 6 [] Q = true)
    (h : go (fun l => decide (l = P++X++Y++Z)) 14 [] rowPool 40 = true)
    (p2 : 2 ≤ P.length) (p4 : P.length ≤ 4)
    (z : ∀ m ∈ Z, 4 ≤ pc 8 m) (budget : cost 8 Z + 2 ≤ 3 * Z.length + P.length)
    (size : Z.length + 2 ≤ P.length) : Covers K P.length Z := by
  obtain ⟨_,ord,bd,_,_,tr⟩ := from_root _ h
  have sub : Z.Sublist (P++X++Y++Z) := List.sublist_append_right _ _
  have inside : Z ⊆ Q := by
    intro m hm
    have w := (cost_lower 8 4 Z z).2 m hm
    have nn := List.length_pos_of_mem hm
    have b := bd m (sub.subset hm)
    refine domain ⟨m,b⟩ (z _ hm) (by dsimp; omega) ?_
    apply compatible_prefix
    intro a b ab
    have below := (ab.trans (List.sublist_append_left P X)).trans (List.sublist_append_left _ Y)
    exact tr a b m (below.append (List.singleton_sublist.mpr hm))
  have high : sm Z up24 ≤ 6 := by
    have u := sm_mono (L:=Z) (f:=up24) (g:=fun _ => 3)
      (fun m hm => cheap_high48 m (bd _ (sub.subset hm)))
    rw [sm_const] at u
    omega
  have good : Prepared (P.length-2) 6 Z Q :=
    ⟨inside,rowSorted_suffix ord,z,by omega,high⟩
  have b := (cost_lower 8 4 Z z).1
  have e := examine_sound K (P.length-2) _ _ _ [] Z Q verified
    (by omega) (by simp [cost]) (by omega) (by simp only [List.nil_append]; omega) good
  rw [show P.length-2+2=P.length by omega,List.nil_append] at e
  exact e
end Review75
#print axioms Review75.cover_suffix48
