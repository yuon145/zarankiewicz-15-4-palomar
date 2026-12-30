module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_14 : Pool := [[21,26,70,97,104]]
noncomputable def out48_1_14 : Pool := ((raw48Group0093.drop 62).take 322) ++ ((raw48Group0094.drop 0).take 384) ++ ((raw48Group0095.drop 0).take 384) ++ ((raw48Group0096.drop 0).take 234)
theorem checked48_1_14 : indexed48 find48_1 [3,12,48,192] pSet1 px1_14 = out48_1_14 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_14 : indexed48 find48_1 [3,12,48,192] pSet1 px1_14 ⊆ raw48 := by
  rw [checked48_1_14]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0093 62 322 (List.mem_iff_getElem.mpr ⟨93,by decide,rfl⟩)),(pick48 raw48s raw48Group0094 0 384 (List.mem_iff_getElem.mpr ⟨94,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0095 0 384 (List.mem_iff_getElem.mpr ⟨95,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0096 0 234 (List.mem_iff_getElem.mpr ⟨96,by decide,rfl⟩))⟩)
end Review75
