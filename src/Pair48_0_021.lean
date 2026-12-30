module
public import Raw48
public import FastY48_0
public import Lookup48_0
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px0_21 : Pool := [[21,69,74,82,104],[21,69,74,97],[21,69,74,97,104],[21,69,74,98],[21,69,82],[21,69,82,88],[21,69,82,88,97],[21,69,82,97],[21,69,82,97,104],[21,69,82,100],[21,69,82,104],[21,69,97],[21,69,97,104],[21,69,98],[21,69,98,104],[21,70],[21,70,73],[21,70,73,82],[21,70,73,82,88],[21,70,73,82,88,97],[21,70,73,82,97]]
noncomputable def out48_0_21 : Pool := ((raw48Group0054.drop 297).take 87) ++ ((raw48Group0055.drop 0).take 278)
theorem checked48_0_21 : indexed48 find48_0 [3,12,48] pSet0 px0_21 = out48_0_21 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_0_21 : indexed48 find48_0 [3,12,48] pSet0 px0_21 ⊆ raw48 := by
  rw [checked48_0_21]
  exact (List.append_subset.mpr ⟨(pick48 raw48s raw48Group0054 297 87 (List.mem_iff_getElem.mpr ⟨54,by decide,rfl⟩)),(pick48 raw48s raw48Group0055 0 278 (List.mem_iff_getElem.mpr ⟨55,by decide,rfl⟩))⟩)
end Review75
