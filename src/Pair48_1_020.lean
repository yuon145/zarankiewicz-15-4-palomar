module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_20 : Pool := [[21,42,70,88,97]]
noncomputable def out48_1_20 : Pool := ((raw48Group0108.drop 377).take 7) ++ ((raw48Group0109.drop 0).take 384) ++ ((raw48Group0110.drop 0).take 384) ++ ((raw48Group0111.drop 0).take 384) ++ ((raw48Group0112.drop 0).take 165)
theorem checked48_1_20 : indexed48 find48_1 [3,12,48,192] pSet1 px1_20 = out48_1_20 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_20 : indexed48 find48_1 [3,12,48,192] pSet1 px1_20 ⊆ raw48 := by
  rw [checked48_1_20]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0108 377 7 (List.mem_iff_getElem.mpr ⟨108,by decide,rfl⟩)),(pick48 raw48s raw48Group0109 0 384 (List.mem_iff_getElem.mpr ⟨109,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0110 0 384 (List.mem_iff_getElem.mpr ⟨110,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0111 0 384 (List.mem_iff_getElem.mpr ⟨111,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0112 0 165 (List.mem_iff_getElem.mpr ⟨112,by decide,rfl⟩))⟩)
end Review75
