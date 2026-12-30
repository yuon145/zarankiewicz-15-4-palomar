module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_3 : Pool := [[21,26,38,69,104],[21,26,38,70],[21,26,38,70,73],[21,26,38,70,73,82],[21,26,38,70,73,82,97],[21,26,38,70,73,82,104],[21,26,38,70,73,97],[21,26,38,70,82],[21,26,38,70,82,104],[21,26,38,70,97]]
noncomputable def out48_1_3 : Pool := ((raw48Group0065.drop 38).take 346) ++ ((raw48Group0066.drop 0).take 384) ++ ((raw48Group0067.drop 0).take 384) ++ ((raw48Group0068.drop 0).take 62)
theorem checked48_1_3 : indexed48 find48_1 [3,12,48,192] pSet1 px1_3 = out48_1_3 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_3 : indexed48 find48_1 [3,12,48,192] pSet1 px1_3 ⊆ raw48 := by
  rw [checked48_1_3]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0065 38 346 (List.mem_iff_getElem.mpr ⟨65,by decide,rfl⟩)),(pick48 raw48s raw48Group0066 0 384 (List.mem_iff_getElem.mpr ⟨66,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0067 0 384 (List.mem_iff_getElem.mpr ⟨67,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0068 0 62 (List.mem_iff_getElem.mpr ⟨68,by decide,rfl⟩))⟩)
end Review75
