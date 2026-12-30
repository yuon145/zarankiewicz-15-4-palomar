module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_21 : Pool := [[21,69],[21,69,82],[21,69,82,88],[21,69,82,100],[21,69,82,104],[21,69,97],[21,69,97,104],[21,69,98],[21,69,98,104],[21,70],[21,70,88],[21,70,88,97],[21,70,104],[21,74]]
noncomputable def out48_1_21 : Pool := ((raw48Group0112.drop 165).take 219) ++ ((raw48Group0113.drop 0).take 384) ++ ((raw48Group0114.drop 0).take 309)
theorem checked48_1_21 : indexed48 find48_1 [3,12,48,192] pSet1 px1_21 = out48_1_21 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_21 : indexed48 find48_1 [3,12,48,192] pSet1 px1_21 ⊆ raw48 := by
  rw [checked48_1_21]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0112 165 219 (List.mem_iff_getElem.mpr ⟨112,by decide,rfl⟩)),(pick48 raw48s raw48Group0113 0 384 (List.mem_iff_getElem.mpr ⟨113,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0114 0 309 (List.mem_iff_getElem.mpr ⟨114,by decide,rfl⟩))⟩)
end Review75
