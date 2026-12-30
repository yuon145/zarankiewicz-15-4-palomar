module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_11 : Pool := [[21,26,70,73,97,100],[21,26,70,81],[21,26,70,81,88],[21,26,70,81,100]]
noncomputable def out48_1_11 : Pool := ((raw48Group0085.drop 263).take 121) ++ ((raw48Group0086.drop 0).take 384) ++ ((raw48Group0087.drop 0).take 297)
theorem checked48_1_11 : indexed48 find48_1 [3,12,48,192] pSet1 px1_11 = out48_1_11 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_11 : indexed48 find48_1 [3,12,48,192] pSet1 px1_11 ⊆ raw48 := by
  rw [checked48_1_11]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0085 263 121 (List.mem_iff_getElem.mpr ⟨85,by decide,rfl⟩)),(pick48 raw48s raw48Group0086 0 384 (List.mem_iff_getElem.mpr ⟨86,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0087 0 297 (List.mem_iff_getElem.mpr ⟨87,by decide,rfl⟩))⟩)
end Review75
