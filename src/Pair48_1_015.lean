module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_15 : Pool := [[21,26,70,98],[21,26,81],[21,26,81,88],[21,26,81,100],[21,26,81,104],[21,26,97],[21,26,97,100],[21,26,97,104],[21,42],[21,42,69],[21,42,69,82]]
noncomputable def out48_1_15 : Pool := ((raw48Group0096.drop 234).take 150) ++ ((raw48Group0097.drop 0).take 384) ++ ((raw48Group0098.drop 0).take 303)
theorem checked48_1_15 : indexed48 find48_1 [3,12,48,192] pSet1 px1_15 = out48_1_15 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_15 : indexed48 find48_1 [3,12,48,192] pSet1 px1_15 ⊆ raw48 := by
  rw [checked48_1_15]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0096 234 150 (List.mem_iff_getElem.mpr ⟨96,by decide,rfl⟩)),(pick48 raw48s raw48Group0097 0 384 (List.mem_iff_getElem.mpr ⟨97,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0098 0 303 (List.mem_iff_getElem.mpr ⟨98,by decide,rfl⟩))⟩)
end Review75
