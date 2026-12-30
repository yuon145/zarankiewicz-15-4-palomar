module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_14 : Pool := [[21,26,70,82,97,100],[21,26,70,82,97,104],[21,26,70,82,100],[21,26,70,82,104],[21,26,70,97],[21,26,70,97,100]]
noncomputable def out48_0_14 : Pool := ((raw48Group0034.drop 49).take 335) ++ ((raw48Group0035.drop 0).take 384) ++ ((raw48Group0036.drop 0).take 126)
theorem checked48_0_14 : indexed48 find48_0 [3,12,48] pSet0 px0_14 = out48_0_14 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_14 : indexed48 find48_0 [3,12,48] pSet0 px0_14 ⊆ raw48 := by
  rw [checked48_0_14]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0034 49 335 (List.mem_iff_getElem.mpr ⟨34,by decide,rfl⟩)),(pick48 raw48s raw48Group0035 0 384 (List.mem_iff_getElem.mpr ⟨35,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0036 0 126 (List.mem_iff_getElem.mpr ⟨36,by decide,rfl⟩))⟩)
end Review75
