module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_22 : Pool := [[21,70,73,82,100],[21,70,73,82,104],[21,70,73,97],[21,70,73,97,100],[21,70,73,98],[21,70,73,98,104],[21,70,82],[21,70,82,88],[21,70,82,104],[21,70,88],[21,70,88,97],[21,70,88,98],[21,70,98],[21,70,98,104],[21,70,100],[21,70,104],[21,74],[21,74,98],[67],[67,76],[67,76,112],[67,84],[67,84,104],[69],[69,74],[69,74,81],[69,74,81,88],[69,74,81,88,98],[69,74,81,98],[69,74,81,100],[69,74,81,104],[69,81],[69,81,88],[69,81,104],[69,82],[69,82,104]]
noncomputable def out48_0_22 : Pool := ((raw48Group0055.drop 278).take 106) ++ ((raw48Group0056.drop 0).take 267)
theorem checked48_0_22 : indexed48 find48_0 [3,12,48] pSet0 px0_22 = out48_0_22 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_22 : indexed48 find48_0 [3,12,48] pSet0 px0_22 ⊆ raw48 := by
  rw [checked48_0_22]
  exact (List.append_subset.mpr ⟨(pick48 raw48s raw48Group0055 278 106 (List.mem_iff_getElem.mpr ⟨55,by decide,rfl⟩)),(pick48 raw48s raw48Group0056 0 267 (List.mem_iff_getElem.mpr ⟨56,by decide,rfl⟩))⟩)
end Review75
