module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_4 : Pool := [[21,26,38,70,97,104],[21,26,38,73],[21,26,38,73,97],[21,26,69],[21,26,69,74]]
noncomputable def out48_1_4 : Pool := ((raw48Group0068.drop 62).take 322) ++ ((raw48Group0069.drop 0).take 384) ++ ((raw48Group0070.drop 0).take 112)
theorem checked48_1_4 : indexed48 find48_1 [3,12,48,192] pSet1 px1_4 = out48_1_4 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_4 : indexed48 find48_1 [3,12,48,192] pSet1 px1_4 ⊆ raw48 := by
  rw [checked48_1_4]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0068 62 322 (List.mem_iff_getElem.mpr ⟨68,by decide,rfl⟩)),(pick48 raw48s raw48Group0069 0 384 (List.mem_iff_getElem.mpr ⟨69,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0070 0 112 (List.mem_iff_getElem.mpr ⟨70,by decide,rfl⟩))⟩)
end Review75
