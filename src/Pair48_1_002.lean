module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_2 : Pool := [[21,26,38,69,88,98],[21,26,38,69,97],[21,26,38,69,97,104],[21,26,38,69,100]]
noncomputable def out48_1_2 : Pool := ((raw48Group0062.drop 140).take 244) ++ ((raw48Group0063.drop 0).take 384) ++ ((raw48Group0064.drop 0).take 384) ++ ((raw48Group0065.drop 0).take 38)
theorem checked48_1_2 : indexed48 find48_1 [3,12,48,192] pSet1 px1_2 = out48_1_2 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_2 : indexed48 find48_1 [3,12,48,192] pSet1 px1_2 ⊆ raw48 := by
  rw [checked48_1_2]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0062 140 244 (List.mem_iff_getElem.mpr ⟨62,by decide,rfl⟩)),(pick48 raw48s raw48Group0063 0 384 (List.mem_iff_getElem.mpr ⟨63,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0064 0 384 (List.mem_iff_getElem.mpr ⟨64,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0065 0 38 (List.mem_iff_getElem.mpr ⟨65,by decide,rfl⟩))⟩)
end Review75
