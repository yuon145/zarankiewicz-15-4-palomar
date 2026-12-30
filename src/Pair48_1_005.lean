module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_5 : Pool := [[21,26,69,74,97],[21,26,69,74,97,104],[21,26,69,82],[21,26,69,82,97]]
noncomputable def out48_1_5 : Pool := ((raw48Group0070.drop 112).take 272) ++ ((raw48Group0071.drop 0).take 384) ++ ((raw48Group0072.drop 0).take 384) ++ ((raw48Group0073.drop 0).take 152)
theorem checked48_1_5 : indexed48 find48_1 [3,12,48,192] pSet1 px1_5 = out48_1_5 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_5 : indexed48 find48_1 [3,12,48,192] pSet1 px1_5 ⊆ raw48 := by
  rw [checked48_1_5]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0070 112 272 (List.mem_iff_getElem.mpr ⟨70,by decide,rfl⟩)),(pick48 raw48s raw48Group0071 0 384 (List.mem_iff_getElem.mpr ⟨71,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0072 0 384 (List.mem_iff_getElem.mpr ⟨72,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0073 0 152 (List.mem_iff_getElem.mpr ⟨73,by decide,rfl⟩))⟩)
end Review75
