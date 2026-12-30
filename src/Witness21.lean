module
public import Block73
public import Color73
@[expose] public section


/-! Relabeling witnesses. A tail row containing both endpoints of one low pair
gives 19. A crossing row next to 21 can be pulled forward unless it avoids
both endpoints of 21 and its high bit. Two such exceptional crossings can
always be changed to 21 and a mask of at most 37, in this order. -/
namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

def doubles21 : List Nat := [19, 35, 67, 131, 28, 44, 76, 140]
def crosses21 : List Nat := [21, 22, 25, 26, 37, 38, 41, 42, 69, 70, 73, 74, 133, 134, 137, 138]
def near21 : List Nat := [21, 22, 25, 26, 37, 38, 41, 69, 70, 73, 133, 134, 137]
def far21 : List Nat := [42, 74, 138]

theorem lower19 (m : Nat) (hm : m ∈ doubles21) :
    ∃ W J : List Nat, W.Perm [3,12,m] ∧ J.Perm (List.range 8) ∧
    W.map (remask J) = [3,12,19] := by
  simp only [doubles21,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[3, 12, 19],[0, 1, 2, 3, 4, 5, 6, 7],by decide +kernel⟩
  · exact ⟨[3, 12, 35],[0, 1, 2, 3, 5, 4, 6, 7],by decide +kernel⟩
  · exact ⟨[3, 12, 67],[0, 1, 2, 3, 6, 4, 5, 7],by decide +kernel⟩
  · exact ⟨[3, 12, 131],[0, 1, 2, 3, 7, 4, 5, 6],by decide +kernel⟩
  · exact ⟨[12, 3, 28],[2, 3, 0, 1, 4, 5, 6, 7],by decide +kernel⟩
  · exact ⟨[12, 3, 44],[2, 3, 0, 1, 5, 4, 6, 7],by decide +kernel⟩
  · exact ⟨[12, 3, 76],[2, 3, 0, 1, 6, 4, 5, 7],by decide +kernel⟩
  · exact ⟨[12, 3, 140],[2, 3, 0, 1, 7, 4, 5, 6],by decide +kernel⟩

theorem near38 (m : Nat) (hm : m ∈ near21) :
    ∃ W J : List Nat, ∃ r : Nat, W.Perm [3,12,21,m] ∧ J.Perm (List.range 8) ∧
    W.map (remask J) = [3,12,21,r] ∧ rowKey r ≤ rowKey 38 := by
  simp only [near21,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[3, 12, 21, 21],[0, 1, 2, 3, 4, 5, 6, 7],21,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 22],[0, 1, 2, 3, 4, 5, 6, 7],22,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 25],[0, 1, 2, 3, 4, 5, 6, 7],25,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 26],[0, 1, 2, 3, 4, 5, 6, 7],26,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 37],[0, 1, 2, 3, 4, 5, 6, 7],37,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 38],[0, 1, 2, 3, 4, 5, 6, 7],38,by decide +kernel⟩
  · exact ⟨[12, 3, 21, 41],[2, 3, 0, 1, 4, 5, 6, 7],38,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 69],[0, 1, 2, 3, 4, 6, 5, 7],37,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 70],[0, 1, 2, 3, 4, 6, 5, 7],38,by decide +kernel⟩
  · exact ⟨[12, 3, 21, 73],[2, 3, 0, 1, 4, 6, 5, 7],38,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 133],[0, 1, 2, 3, 4, 7, 5, 6],37,by decide +kernel⟩
  · exact ⟨[3, 12, 21, 134],[0, 1, 2, 3, 4, 7, 5, 6],38,by decide +kernel⟩
  · exact ⟨[12, 3, 21, 137],[2, 3, 0, 1, 4, 7, 5, 6],38,by decide +kernel⟩

theorem far38 (m n : Nat) (hm : m ∈ far21) (hn : n ∈ far21) :
    ∃ W J : List Nat, ∃ r : Nat, W.Perm [3,12,m,n] ∧ J.Perm (List.range 8) ∧
    W.map (remask J) = [3,12,21,r] ∧ rowKey r ≤ rowKey 38 := by
  simp only [far21,List.mem_cons,List.not_mem_nil,or_false] at hm hn
  rcases hm with rfl|rfl|rfl <;> rcases hn with rfl|rfl|rfl
  · exact ⟨[3, 12, 42, 42],[1, 0, 3, 2, 5, 4, 6, 7],21,by decide +kernel⟩
  · exact ⟨[3, 12, 42, 74],[1, 0, 3, 2, 5, 6, 4, 7],37,by decide +kernel⟩
  · exact ⟨[3, 12, 42, 138],[1, 0, 3, 2, 5, 7, 4, 6],37,by decide +kernel⟩
  · exact ⟨[3, 12, 74, 42],[1, 0, 3, 2, 6, 5, 4, 7],37,by decide +kernel⟩
  · exact ⟨[3, 12, 74, 74],[1, 0, 3, 2, 6, 4, 5, 7],21,by decide +kernel⟩
  · exact ⟨[3, 12, 74, 138],[1, 0, 3, 2, 6, 7, 4, 5],37,by decide +kernel⟩
  · exact ⟨[3, 12, 138, 42],[1, 0, 3, 2, 7, 5, 4, 6],37,by decide +kernel⟩
  · exact ⟨[3, 12, 138, 74],[1, 0, 3, 2, 7, 6, 4, 5],37,by decide +kernel⟩
  · exact ⟨[3, 12, 138, 138],[1, 0, 3, 2, 7, 4, 5, 6],21,by decide +kernel⟩

end Review74
