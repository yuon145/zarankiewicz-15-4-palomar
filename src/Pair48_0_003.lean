module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_3 : Pool := [[21,26,38,67,88],[21,26,38,67,88,100],[21,26,38,67,104],[21,26,38,69],[21,26,38,69,74]]
noncomputable def out48_0_3 : Pool := ((raw48Group0005.drop 249).take 135) ++ ((raw48Group0006.drop 0).take 384) ++ ((raw48Group0007.drop 0).take 384) ++ ((raw48Group0008.drop 0).take 195)
theorem checked48_0_3 : indexed48 find48_0 [3,12,48] pSet0 px0_3 = out48_0_3 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_3 : indexed48 find48_0 [3,12,48] pSet0 px0_3 ⊆ raw48 := by
  rw [checked48_0_3]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0005 249 135 (List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩)),(pick48 raw48s raw48Group0006 0 384 (List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0007 0 384 (List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0008 0 195 (List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩))⟩)
end Review75
