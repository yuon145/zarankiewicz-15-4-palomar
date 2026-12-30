module
public import Reach73
@[expose] public section


namespace Phase73
open Review72 Phase72

/-- Explicit children of the reachable four-row prefix, before fifth-row cuts. -/
def actual41 : List Node :=
  (actual25.filter (fun y => y.rows == [3,5,25,41])).flatMap (children 9)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem actual41_rows :
    actual41.map Node.rows = [[3,5,25,41,50],[3,5,25,41,52],[3,5,25,41,73],
      [3,5,25,41,74],[3,5,25,41,76],[3,5,25,41,81],[3,5,25,41,82],
      [3,5,25,41,84],[3,5,25,41,88],[3,5,25,41,97],[3,5,25,41,98],
      [3,5,25,41,100],[3,5,25,41,104],[3,5,25,41,112],[3,5,25,41,193],
      [3,5,25,41,194],[3,5,25,41,196],[3,5,25,41,200],[3,5,25,41,208],
      [3,5,25,41,224]] := by
  decide +kernel

theorem actual41_mem (z : Node) : z ∈ actual41 ↔
    ∃ y ∈ actual25, y.rows = [3,5,25,41] ∧ z ∈ children 9 y := by
  simp only [actual41,List.mem_flatMap,List.mem_filter,beq_iff_eq,and_assoc]

theorem actual41_shape (x y z : Node) (hx : x ∈ frontier 11 3 root)
    (xx : x.rows = [3,5,25]) (hy : y ∈ children 10 x)
    (yy : y.rows = [3,5,25,41]) (hz : z ∈ children 9 y) :
    ∃ e, z.rows = [3,5,25,41,e] := by
  have h : z ∈ actual41 := (actual41_mem z).mpr
    ⟨y,(actual25_mem y).mpr ⟨x,hx,xx,hy⟩,yy,hz⟩
  have h' : z.rows ∈ actual41.map Node.rows := List.mem_map_of_mem h
  rw [actual41_rows] at h'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
  rcases h' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact ⟨_,h⟩

/-- The retained prefix occurs in the unpruned frontier. -/
theorem fifty_reached :
    ∃ x ∈ frontier 11 3 root, x.rows = [3,5,25] ∧
      ∃ y ∈ children 10 x, y.rows = [3,5,25,41] ∧
        ∃ z ∈ children 9 y, z.rows = [3,5,25,41,50] := by
  have h : [3,5,25,41,50] ∈ actual41.map Node.rows := by
    rw [actual41_rows]
    exact List.mem_cons_self
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
  obtain ⟨y,hy,yy,yz⟩ := (actual41_mem z).mp hz
  obtain ⟨x,hx,xx,xy⟩ := (actual25_mem y).mp hy
  exact ⟨x,hx,xx,y,xy,yy,z,yz,eq⟩

end Phase73
