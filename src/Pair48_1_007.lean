module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_7 : Pool := [[21,26,69,82,104],[21,26,69,97]]
noncomputable def out48_1_7 : Pool := ((raw48Group0075.drop 80).take 304) ++ ((raw48Group0076.drop 0).take 384) ++ ((raw48Group0077.drop 0).take 73)
theorem checked48_1_7 : indexed48 find48_1 [3,12,48,192] pSet1 px1_7 = out48_1_7 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_7 : indexed48 find48_1 [3,12,48,192] pSet1 px1_7 ⊆ raw48 := by
  rw [checked48_1_7]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0075 80 304 (List.mem_iff_getElem.mpr ⟨75,by decide,rfl⟩)),(pick48 raw48s raw48Group0076 0 384 (List.mem_iff_getElem.mpr ⟨76,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0077 0 73 (List.mem_iff_getElem.mpr ⟨77,by decide,rfl⟩))⟩)
end Review75
