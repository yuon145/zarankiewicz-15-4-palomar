module
public import HAll
public import HMatrix
@[expose] public section


/-! This exclusion uses neither the other degree branches nor a smaller
Zarankiewicz bound. All finite enumeration is checked via kernel reduction. -/
namespace High
open Z15 Deletion EncodeTail
theorem no_block (M : Mat) (R C : List I) (block : Block M R C) : False := by
  let F := fun W : List Nat => ∃ U V, Block M U V ∧ encode M U V = W
  have v := valid_of_block block
  obtain ⟨D,⟨U,V,b,rfl⟩,lw,mn⟩ := choose_list_min 14 F ⟨_,⟨R,C,block,rfl⟩,v.len⟩
  have val := valid_of_block b
  have o : Optimal (encode M U V) := by
    intro X Q pv pq
    obtain ⟨R',C',pr',pc',e⟩ := rotate_encode M U V X Q b.lc pv pq
    exact mn _ ⟨R',C',b.perm pr' pc',e⟩ (by rw [List.length_map,pv.length_eq,lw])
  exact Chunks.impossible _ val o (o.sorted val.bd)

theorem exclude_fourteen : ¬ ∃ M, Regular M 14 15 := by
  rintro ⟨M,h⟩
  obtain ⟨D,v,o,s⟩ := high_select h
  exact Chunks.impossible D v o s

theorem cap13 (M : Mat) (core : Core M) (low : MinNine M) : Cap M 13 := by
  apply Classical.byContradiction
  intro big
  exact exclude_fourteen ⟨M,core,low,big,cap15 M⟩
end High
#check @High.exclude_fourteen
#print axioms High.no_block
#print axioms High.exclude_fourteen
#print axioms High.cap13
