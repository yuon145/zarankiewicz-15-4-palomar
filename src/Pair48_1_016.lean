module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_16 : Pool := [[21,42,69,82,88]]
noncomputable def out48_1_16 : Pool := ((raw48Group0098.drop 303).take 81) ++ ((raw48Group0099.drop 0).take 384) ++ ((raw48Group0100.drop 0).take 207)
theorem checked48_1_16 : indexed48 find48_1 [3,12,48,192] pSet1 px1_16 = out48_1_16 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_16 : indexed48 find48_1 [3,12,48,192] pSet1 px1_16 ⊆ raw48 := by
  rw [checked48_1_16]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0098 303 81 (List.mem_iff_getElem.mpr ⟨98,by decide,rfl⟩)),(pick48 raw48s raw48Group0099 0 384 (List.mem_iff_getElem.mpr ⟨99,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0100 0 207 (List.mem_iff_getElem.mpr ⟨100,by decide,rfl⟩))⟩)
end Review75
