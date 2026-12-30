module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_6 : Pool := [[21,26,69,82,97,104],[21,26,69,82,100]]
noncomputable def out48_1_6 : Pool := ((raw48Group0073.drop 152).take 232) ++ ((raw48Group0074.drop 0).take 384) ++ ((raw48Group0075.drop 0).take 80)
theorem checked48_1_6 : indexed48 find48_1 [3,12,48,192] pSet1 px1_6 = out48_1_6 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_6 : indexed48 find48_1 [3,12,48,192] pSet1 px1_6 ⊆ raw48 := by
  rw [checked48_1_6]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0073 152 232 (List.mem_iff_getElem.mpr ⟨73,by decide,rfl⟩)),(pick48 raw48s raw48Group0074 0 384 (List.mem_iff_getElem.mpr ⟨74,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0075 0 80 (List.mem_iff_getElem.mpr ⟨75,by decide,rfl⟩))⟩)
end Review75
