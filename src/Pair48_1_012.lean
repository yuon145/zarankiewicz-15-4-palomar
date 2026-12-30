module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_12 : Pool := [[21,26,70,81,104],[21,26,70,82],[21,26,70,82,100],[21,26,70,82,104]]
noncomputable def out48_1_12 : Pool := ((raw48Group0087.drop 297).take 87) ++ ((raw48Group0088.drop 0).take 384) ++ ((raw48Group0089.drop 0).take 384) ++ ((raw48Group0090.drop 0).take 354)
theorem checked48_1_12 : indexed48 find48_1 [3,12,48,192] pSet1 px1_12 = out48_1_12 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_12 : indexed48 find48_1 [3,12,48,192] pSet1 px1_12 ⊆ raw48 := by
  rw [checked48_1_12]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0087 297 87 (List.mem_iff_getElem.mpr ⟨87,by decide,rfl⟩)),(pick48 raw48s raw48Group0088 0 384 (List.mem_iff_getElem.mpr ⟨88,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0089 0 384 (List.mem_iff_getElem.mpr ⟨89,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0090 0 354 (List.mem_iff_getElem.mpr ⟨90,by decide,rfl⟩))⟩)
end Review75
