module
public import Force37
@[expose] public section

namespace Review75
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def otherPair48 : List Nat := [65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160]
theorem lowerPair48 (m : Nat) (hm : m ∈ otherPair48) :
    ∃ W J D : List Nat, W.Perm [3,12,48,m] ∧ J.Perm (List.range 8) ∧
       W.map (remask J) = D ∧ smaller (D.map rowKey) ([3,12,48].map rowKey) = true := by
  simp only [otherPair48,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[3, 12, 65, 48],[0, 1, 2, 3, 4, 6, 5, 7],[3, 12, 33, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 66, 48],[0, 1, 2, 3, 4, 6, 5, 7],[3, 12, 34, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 68, 48],[0, 1, 2, 3, 4, 6, 5, 7],[3, 12, 36, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 72, 48],[0, 1, 2, 3, 4, 6, 5, 7],[3, 12, 40, 80],by decide +kernel⟩
  · exact ⟨[3, 48, 80, 12],[0, 1, 4, 5, 2, 6, 3, 7],[3, 12, 36, 80],by decide +kernel⟩
  · exact ⟨[3, 48, 96, 12],[0, 1, 4, 5, 2, 6, 3, 7],[3, 12, 40, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 129, 48],[0, 1, 2, 3, 4, 7, 5, 6],[3, 12, 33, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 130, 48],[0, 1, 2, 3, 4, 7, 5, 6],[3, 12, 34, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 132, 48],[0, 1, 2, 3, 4, 7, 5, 6],[3, 12, 36, 80],by decide +kernel⟩
  · exact ⟨[3, 12, 136, 48],[0, 1, 2, 3, 4, 7, 5, 6],[3, 12, 40, 80],by decide +kernel⟩
  · exact ⟨[3, 48, 144, 12],[0, 1, 4, 5, 2, 7, 3, 6],[3, 12, 36, 80],by decide +kernel⟩
  · exact ⟨[3, 48, 160, 12],[0, 1, 4, 5, 2, 7, 3, 6],[3, 12, 40, 80],by decide +kernel⟩

def lowTriple48 : List Nat := [21, 22, 25, 26, 37, 38, 41, 42, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112]
theorem lowerTriple48 (m : Nat) (hm : m ∈ lowTriple48) :
    ∃ W J : List Nat, ∃ r : Nat, W.Perm [3,12,48,m] ∧ J.Perm (List.range 8) ∧
      W.map (remask J) = [3,12,48,r] ∧ rowKey r ≤ rowKey 69 := by
  simp only [lowTriple48,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[3, 12, 48, 21],[0, 1, 2, 3, 4, 5, 6, 7],21,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 22],[0, 1, 2, 3, 4, 5, 6, 7],22,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 25],[0, 1, 2, 3, 4, 5, 6, 7],25,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 26],[0, 1, 2, 3, 4, 5, 6, 7],26,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 37],[0, 1, 2, 3, 4, 5, 6, 7],37,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 38],[0, 1, 2, 3, 4, 5, 6, 7],38,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 41],[0, 1, 2, 3, 4, 5, 6, 7],41,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 42],[0, 1, 2, 3, 4, 5, 6, 7],42,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 67],[0, 1, 2, 3, 4, 5, 6, 7],67,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 69],[0, 1, 2, 3, 4, 5, 6, 7],69,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 70],[1, 0, 2, 3, 4, 5, 6, 7],69,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 73],[0, 1, 3, 2, 4, 5, 6, 7],69,by decide +kernel⟩
  · exact ⟨[3, 12, 48, 74],[1, 0, 3, 2, 4, 5, 6, 7],69,by decide +kernel⟩
  · exact ⟨[12, 3, 48, 76],[2, 3, 0, 1, 4, 5, 6, 7],67,by decide +kernel⟩
  · exact ⟨[3, 48, 12, 81],[0, 1, 4, 5, 2, 3, 6, 7],69,by decide +kernel⟩
  · exact ⟨[3, 48, 12, 82],[1, 0, 4, 5, 2, 3, 6, 7],69,by decide +kernel⟩
  · exact ⟨[12, 48, 3, 84],[2, 3, 4, 5, 0, 1, 6, 7],69,by decide +kernel⟩
  · exact ⟨[12, 48, 3, 88],[3, 2, 4, 5, 0, 1, 6, 7],69,by decide +kernel⟩
  · exact ⟨[3, 48, 12, 97],[0, 1, 5, 4, 2, 3, 6, 7],69,by decide +kernel⟩
  · exact ⟨[3, 48, 12, 98],[1, 0, 5, 4, 2, 3, 6, 7],69,by decide +kernel⟩
  · exact ⟨[12, 48, 3, 100],[2, 3, 5, 4, 0, 1, 6, 7],69,by decide +kernel⟩
  · exact ⟨[12, 48, 3, 104],[3, 2, 5, 4, 0, 1, 6, 7],69,by decide +kernel⟩
  · exact ⟨[48, 3, 12, 112],[4, 5, 0, 1, 2, 3, 6, 7],67,by decide +kernel⟩

end Review75
#print axioms Review75.lowerPair48
#print axioms Review75.lowerTriple48
