module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_13 : Pool := [[21,26,70,97],[21,26,70,97,100]]
noncomputable def out48_1_13 : Pool := ((raw48Group0090.drop 354).take 30) ++ ((raw48Group0091.drop 0).take 384) ++ ((raw48Group0092.drop 0).take 384) ++ ((raw48Group0093.drop 0).take 62)
theorem checked48_1_13 : indexed48 find48_1 [3,12,48,192] pSet1 px1_13 = out48_1_13 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_13 : indexed48 find48_1 [3,12,48,192] pSet1 px1_13 ⊆ raw48 := by
  rw [checked48_1_13]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0090 354 30 (List.mem_iff_getElem.mpr ⟨90,by decide,rfl⟩)),(pick48 raw48s raw48Group0091 0 384 (List.mem_iff_getElem.mpr ⟨91,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0092 0 384 (List.mem_iff_getElem.mpr ⟨92,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0093 0 62 (List.mem_iff_getElem.mpr ⟨93,by decide,rfl⟩))⟩)
end Review75
