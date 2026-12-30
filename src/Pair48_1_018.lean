module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_18 : Pool := [[21,42,69,82,104]]
noncomputable def out48_1_18 : Pool := ((raw48Group0102.drop 111).take 273) ++ ((raw48Group0103.drop 0).take 384) ++ ((raw48Group0104.drop 0).take 384) ++ ((raw48Group0105.drop 0).take 283)
theorem checked48_1_18 : indexed48 find48_1 [3,12,48,192] pSet1 px1_18 = out48_1_18 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_18 : indexed48 find48_1 [3,12,48,192] pSet1 px1_18 ⊆ raw48 := by
  rw [checked48_1_18]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0102 111 273 (List.mem_iff_getElem.mpr ⟨102,by decide,rfl⟩)),(pick48 raw48s raw48Group0103 0 384 (List.mem_iff_getElem.mpr ⟨103,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0104 0 384 (List.mem_iff_getElem.mpr ⟨104,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0105 0 283 (List.mem_iff_getElem.mpr ⟨105,by decide,rfl⟩))⟩)
end Review75
