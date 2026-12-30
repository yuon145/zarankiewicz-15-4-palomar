module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_17 : Pool := [[21,42,69,82,100]]
noncomputable def out48_1_17 : Pool := ((raw48Group0100.drop 207).take 177) ++ ((raw48Group0101.drop 0).take 384) ++ ((raw48Group0102.drop 0).take 111)
theorem checked48_1_17 : indexed48 find48_1 [3,12,48,192] pSet1 px1_17 = out48_1_17 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_17 : indexed48 find48_1 [3,12,48,192] pSet1 px1_17 ⊆ raw48 := by
  rw [checked48_1_17]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0100 207 177 (List.mem_iff_getElem.mpr ⟨100,by decide,rfl⟩)),(pick48 raw48s raw48Group0101 0 384 (List.mem_iff_getElem.mpr ⟨101,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0102 0 111 (List.mem_iff_getElem.mpr ⟨102,by decide,rfl⟩))⟩)
end Review75
