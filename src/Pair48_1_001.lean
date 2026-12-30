module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_1 : Pool := [[21,26,38,69,82,104],[21,26,38,69,88],[21,26,38,69,88,97]]
noncomputable def out48_1_1 : Pool := ((raw48Group0059.drop 326).take 58) ++ ((raw48Group0060.drop 0).take 384) ++ ((raw48Group0061.drop 0).take 384) ++ ((raw48Group0062.drop 0).take 140)
theorem checked48_1_1 : indexed48 find48_1 [3,12,48,192] pSet1 px1_1 = out48_1_1 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_1 : indexed48 find48_1 [3,12,48,192] pSet1 px1_1 ⊆ raw48 := by
  rw [checked48_1_1]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0059 326 58 (List.mem_iff_getElem.mpr ⟨59,by decide,rfl⟩)),(pick48 raw48s raw48Group0060 0 384 (List.mem_iff_getElem.mpr ⟨60,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0061 0 384 (List.mem_iff_getElem.mpr ⟨61,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0062 0 140 (List.mem_iff_getElem.mpr ⟨62,by decide,rfl⟩))⟩)
end Review75
