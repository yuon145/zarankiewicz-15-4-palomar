module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_10 : Pool := [[21,26,70],[21,26,70,73],[21,26,70,73,81],[21,26,70,73,81,100],[21,26,70,73,81,104],[21,26,70,73,97]]
noncomputable def out48_1_10 : Pool := ((raw48Group0082.drop 337).take 47) ++ ((raw48Group0083.drop 0).take 384) ++ ((raw48Group0084.drop 0).take 384) ++ ((raw48Group0085.drop 0).take 263)
theorem checked48_1_10 : indexed48 find48_1 [3,12,48,192] pSet1 px1_10 = out48_1_10 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_10 : indexed48 find48_1 [3,12,48,192] pSet1 px1_10 ⊆ raw48 := by
  rw [checked48_1_10]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0082 337 47 (List.mem_iff_getElem.mpr ⟨82,by decide,rfl⟩)),(pick48 raw48s raw48Group0083 0 384 (List.mem_iff_getElem.mpr ⟨83,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0084 0 384 (List.mem_iff_getElem.mpr ⟨84,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0085 0 263 (List.mem_iff_getElem.mpr ⟨85,by decide,rfl⟩))⟩)
end Review75
