module
public import JoinTest0
public import JoinTest1
public import JoinTest2
public import JoinTest3
public import JoinTest4
public import JoinTest5
public import JoinTest6
public import JoinTest7
public import Raw21
public import HeadsList
@[expose] public section

namespace Review74
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem lookup_checked : tails21.all holds21 = true := by
  have e : tails21 = tail0 ++ tail1 ++ tail2 ++ tail3 ++ (tail4 ++ tail5) ++
      (tail6 ++ tail7) ++ (tail8 ++ tail9 ++ tail10 ++ tail11) ++
      (tail12 ++ tail13 ++ tail14 ++ tail15 ++ tail16 ++ tail17 ++ tail18) := by
    simp only [tails21,List.append_assoc]
  rw [e]
  rw [List.all_append,List.all_append,List.all_append,List.all_append,
      List.all_append,List.all_append,List.all_append]
  rw [chkJoin0,chkJoin1,chkJoin2,chkJoin3,chkJoin4,chkJoin5,chkJoin6,chkJoin7]
  rfl
theorem match_rows21 : prefixes21.flatMap combine21 = raw21 := by rfl

theorem joined21 (P Y : List Nat) (hp : P ∈ prefixes21) (hy : Y ∈ tails21)
    (cap : ∀ j, j < 8 → Phase72.countCol (P ++ Y) j = 5) : P ++ Y ∈ raw21 := by
  rw [← match_rows21, List.mem_flatMap]
  refine ⟨P,hp,?_⟩
  rw [combine21,code_full21 P Y cap,List.mem_map]
  exact ⟨Y,of_decide_eq_true (List.all_eq_true.mp lookup_checked _ hy),rfl⟩
end Review74
#print axioms Review74.joined21
