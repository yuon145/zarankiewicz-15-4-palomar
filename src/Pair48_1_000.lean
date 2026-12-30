module
public import Raw48
public import FastY48_1
public import Lookup48_1
@[expose] public section

namespace Review75
open Phase75
set_option maxRecDepth 120000
set_option maxHeartbeats 130000000
def px1_0 : Pool := [[],[21],[21,26],[21,26,38],[21,26,38,41],[21,26,38,41,69],[21,26,38,41,69,74],[21,26,38,41,69,74,97],[21,26,38,41,69,82],[21,26,38,41,69,82,100],[21,26,38,41,69,82,104],[21,26,38,41,69,97],[21,26,38,69],[21,26,38,69,74],[21,26,38,69,74,97],[21,26,38,69,74,97,104],[21,26,38,69,74,98],[21,26,38,69,82],[21,26,38,69,82,97],[21,26,38,69,82,97,104],[21,26,38,69,82,100]]
noncomputable def out48_1_0 : Pool := ((raw48Group0056.drop 267).take 117) ++ ((raw48Group0057.drop 0).take 384) ++ ((raw48Group0058.drop 0).take 384) ++ ((raw48Group0059.drop 0).take 326)
theorem checked48_1_0 : indexed48 find48_1 [3,12,48,192] pSet1 px1_0 = out48_1_0 := by
  apply beq_iff_eq.mp
  decide +kernel
theorem in48_1_0 : indexed48 find48_1 [3,12,48,192] pSet1 px1_0 ⊆ raw48 := by
  rw [checked48_1_0]
  exact (List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(pick48 raw48s raw48Group0056 267 117 (List.mem_iff_getElem.mpr ⟨56,by decide,rfl⟩)),(pick48 raw48s raw48Group0057 0 384 (List.mem_iff_getElem.mpr ⟨57,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0058 0 384 (List.mem_iff_getElem.mpr ⟨58,by decide,rfl⟩))⟩),(pick48 raw48s raw48Group0059 0 326 (List.mem_iff_getElem.mpr ⟨59,by decide,rfl⟩))⟩)
end Review75
