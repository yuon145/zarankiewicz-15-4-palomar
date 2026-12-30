module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_8 : Pool := [[21,26,69,97,104],[21,26,69,98]]
noncomputable def out48_1_8 : Pool := ((raw48Group0077.drop 73).take 311) ++ ((raw48Group0078.drop 0).take 384) ++ ((raw48Group0079.drop 0).take 165)
theorem checked48_1_8 : indexed48 find48_1 [3,12,48,192] pSet1 px1_8 = out48_1_8 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_8 : indexed48 find48_1 [3,12,48,192] pSet1 px1_8 ⊆ raw48 := by
  rw [checked48_1_8]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0077 73 311 (List.mem_iff_getElem.mpr ⟨77,by decide,rfl⟩)),(pick48 raw48s raw48Group0078 0 384 (List.mem_iff_getElem.mpr ⟨78,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0079 0 165 (List.mem_iff_getElem.mpr ⟨79,by decide,rfl⟩))⟩)
end Review75
