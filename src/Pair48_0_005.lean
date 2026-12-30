module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_5 : Pool := [[21,26,38,69,82,97,104],[21,26,38,69,82,100],[21,26,38,69,82,104],[21,26,38,69,88],[21,26,38,69,88,97]]
noncomputable def out48_0_5 : Pool := ((raw48Group0010.drop 150).take 234) ++ ((raw48Group0011.drop 0).take 384) ++ ((raw48Group0012.drop 0).take 384) ++ ((raw48Group0013.drop 0).take 144)
theorem checked48_0_5 : indexed48 find48_0 [3,12,48] pSet0 px0_5 = out48_0_5 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_5 : indexed48 find48_0 [3,12,48] pSet0 px0_5 ⊆ raw48 := by
  rw [checked48_0_5]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0010 150 234 (List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩)),(pick48 raw48s raw48Group0011 0 384 (List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0012 0 384 (List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0013 0 144 (List.mem_iff_getElem.mpr ⟨13,by decide,rfl⟩))⟩)
end Review75
