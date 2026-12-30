module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_9 : Pool := [[21,26,69,98,104]]
noncomputable def out48_1_9 : Pool := ((raw48Group0079.drop 165).take 219) ++ ((raw48Group0080.drop 0).take 384) ++ ((raw48Group0081.drop 0).take 384) ++ ((raw48Group0082.drop 0).take 337)
theorem checked48_1_9 : indexed48 find48_1 [3,12,48,192] pSet1 px1_9 = out48_1_9 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_9 : indexed48 find48_1 [3,12,48,192] pSet1 px1_9 ⊆ raw48 := by
  rw [checked48_1_9]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0079 165 219 (List.mem_iff_getElem.mpr ⟨79,by decide,rfl⟩)),(pick48 raw48s raw48Group0080 0 384 (List.mem_iff_getElem.mpr ⟨80,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0081 0 384 (List.mem_iff_getElem.mpr ⟨81,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0082 0 337 (List.mem_iff_getElem.mpr ⟨82,by decide,rfl⟩))⟩)
end Review75
