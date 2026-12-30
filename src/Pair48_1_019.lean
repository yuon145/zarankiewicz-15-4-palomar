module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_19 : Pool := [[21,42,69,97],[21,42,69,97,104],[21,42,69,98],[21,42,70],[21,42,70,82],[21,42,70,82,88],[21,42,70,88]]
noncomputable def out48_1_19 : Pool := ((raw48Group0105.drop 283).take 101) ++ ((raw48Group0106.drop 0).take 384) ++ ((raw48Group0107.drop 0).take 384) ++ ((raw48Group0108.drop 0).take 377)
theorem checked48_1_19 : indexed48 find48_1 [3,12,48,192] pSet1 px1_19 = out48_1_19 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_19 : indexed48 find48_1 [3,12,48,192] pSet1 px1_19 ⊆ raw48 := by
  rw [checked48_1_19]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0105 283 101 (List.mem_iff_getElem.mpr ⟨105,by decide,rfl⟩)),(pick48 raw48s raw48Group0106 0 384 (List.mem_iff_getElem.mpr ⟨106,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0107 0 384 (List.mem_iff_getElem.mpr ⟨107,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0108 0 377 (List.mem_iff_getElem.mpr ⟨108,by decide,rfl⟩))⟩)
end Review75
