module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_9 : Pool := [[21,26,67,76,112],[21,26,67,84],[21,26,67,84,104],[21,26,67,100],[21,26,67,112],[21,26,69],[21,26,69,74],[21,26,69,74,97],[21,26,69,74,97,104],[21,26,69,74,112],[21,26,69,82]]
noncomputable def out48_0_9 : Pool := ((raw48Group0021.drop 152).take 232) ++ ((raw48Group0022.drop 0).take 384) ++ ((raw48Group0023.drop 0).take 384) ++ ((raw48Group0024.drop 0).take 284)
theorem checked48_0_9 : indexed48 find48_0 [3,12,48] pSet0 px0_9 = out48_0_9 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_9 : indexed48 find48_0 [3,12,48] pSet0 px0_9 ⊆ raw48 := by
  rw [checked48_0_9]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0021 152 232 (List.mem_iff_getElem.mpr ⟨21,by decide,rfl⟩)),(pick48 raw48s raw48Group0022 0 384 (List.mem_iff_getElem.mpr ⟨22,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0023 0 384 (List.mem_iff_getElem.mpr ⟨23,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0024 0 284 (List.mem_iff_getElem.mpr ⟨24,by decide,rfl⟩))⟩)
end Review75
