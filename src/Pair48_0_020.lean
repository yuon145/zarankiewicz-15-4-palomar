module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_20 : Pool := [[21,42,70,73,82,100],[21,42,70,82],[21,42,70,82,88],[21,42,70,88],[21,42,70,88,97],[21,67],[21,67,76],[21,67,76,112],[21,67,84],[21,67,84,104],[21,67,88],[21,67,88,100],[21,67,104],[21,69],[21,69,74],[21,69,74,82],[21,69,74,82,97],[21,69,74,82,97,104],[21,69,74,82,100]]
noncomputable def out48_0_20 : Pool := ((raw48Group0051.drop 340).take 44) ++ ((raw48Group0052.drop 0).take 384) ++ ((raw48Group0053.drop 0).take 384) ++ ((raw48Group0054.drop 0).take 297)
theorem checked48_0_20 : indexed48 find48_0 [3,12,48] pSet0 px0_20 = out48_0_20 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_20 : indexed48 find48_0 [3,12,48] pSet0 px0_20 ⊆ raw48 := by
  rw [checked48_0_20]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0051 340 44 (List.mem_iff_getElem.mpr ⟨51,by decide,rfl⟩)),(pick48 raw48s raw48Group0052 0 384 (List.mem_iff_getElem.mpr ⟨52,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0053 0 384 (List.mem_iff_getElem.mpr ⟨53,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0054 0 297 (List.mem_iff_getElem.mpr ⟨54,by decide,rfl⟩))⟩)
end Review75
