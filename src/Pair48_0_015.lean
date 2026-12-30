module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_15 : Pool := [[21,26,70,97,104],[21,26,70,98],[21,26,70,112],[21,26,81],[21,26,81,88],[21,26,81,88,98],[21,26,81,88,98,100],[21,26,81,98],[21,26,81,98,100],[21,26,81,98,104],[21,26,81,100],[21,26,81,104],[21,26,97],[21,26,97,100],[21,26,97,104],[21,26,112],[21,42],[21,42,67],[21,42,67,76]]
noncomputable def out48_0_15 : Pool := ((raw48Group0036.drop 126).take 258) ++ ((raw48Group0037.drop 0).take 384) ++ ((raw48Group0038.drop 0).take 384) ++ ((raw48Group0039.drop 0).take 58)
theorem checked48_0_15 : indexed48 find48_0 [3,12,48] pSet0 px0_15 = out48_0_15 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_15 : indexed48 find48_0 [3,12,48] pSet0 px0_15 ⊆ raw48 := by
  rw [checked48_0_15]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0036 126 258 (List.mem_iff_getElem.mpr ⟨36,by decide,rfl⟩)),(pick48 raw48s raw48Group0037 0 384 (List.mem_iff_getElem.mpr ⟨37,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0038 0 384 (List.mem_iff_getElem.mpr ⟨38,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0039 0 58 (List.mem_iff_getElem.mpr ⟨39,by decide,rfl⟩))⟩)
end Review75
