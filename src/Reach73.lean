module
public import Block73
@[expose] public section

namespace Phase73
open Review72 Phase72

def actual25 : List Node :=
  ((frontier 11 3 root).filter (fun x => x.rows == [3,5,25])).flatMap (children 10)

def seven : List (List Nat) :=
  [[3,5,25,41],[3,5,25,42],[3,5,25,56],[3,5,25,97],[3,5,25,98],[3,5,25,104],[3,5,25,224]]

-- Keep only the requested parent before generating its children.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem actual25_rows :
    actual25.map Node.rows = [[3,5,25,41],[3,5,25,42],[3,5,25,44],[3,5,25,56],
      [3,5,25,97],[3,5,25,98],[3,5,25,100],[3,5,25,104],[3,5,25,224]] := by
  decide +kernel

theorem actual25_after_cuts :
    ((actual25.map Node.rows).filter fun p => !cuts4.contains p) = seven := by
  rw [actual25_rows]
  decide +kernel

theorem actual25_mem (y : Node) : y ∈ actual25 ↔
    ∃ x ∈ frontier 11 3 root, x.rows = [3,5,25] ∧ y ∈ children 10 x := by
  simp only [actual25,List.mem_flatMap,List.mem_filter,beq_iff_eq,and_assoc]

-- Non-vacuity, including a concrete checked node for every excluded prefix.
theorem six_reached : ∀ p ∈ cuts73, ∃ x ∈ frontier 11 3 root, x.rows = [3,5,25] ∧
    ∃ y ∈ children 10 x, y.rows = p ∧ y.rows ∉ cuts4 ∧ Blocked 10 y := by
  intro p hp
  have ok : p ∈ seven := (by decide : ∀ q ∈ cuts73, q ∈ seven) p hp
  rw [← actual25_after_cuts,List.mem_filter,List.mem_map] at ok
  obtain ⟨⟨y,hy,eq⟩,no⟩ := ok
  obtain ⟨x,hx,rows,child⟩ := (actual25_mem y).mp hy
  subst p
  exact ⟨x,hx,rows,y,child,rfl,by simpa using no,six_blocked x y hx child hp⟩
end Phase73
