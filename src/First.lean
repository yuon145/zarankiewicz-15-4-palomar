module
public import Shard
@[expose] public section

namespace Phase72
def firstThree : List (List Nat) :=
  [[3,3,28],[3,5,24],[3,5,25],[3,5,26],[3,5,28],[3,5,56],
   [3,12,17],[3,12,19],[3,12,20],[3,12,21],[3,12,28],[3,12,48],
   [3,12,49],[3,12,52],[3,12,112]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem first_three : (frontier 11 3 root).map Node.rows = firstThree := by
  decide +kernel

theorem search_by_first_three :
    search = false ↔ ∀ p ∈ firstThree, ∀ x ∈ frontier 11 3 root,
      x.rows = p → solve fastFinish 11 x = false := by
  rw [← all_jobs_iff 3 11 rfl]
  constructor
  · intro h _ _ x hx _
    exact h x hx
  · intro h x hx
    apply h x.rows _ x hx rfl
    rw [← first_three]
    exact List.mem_map_of_mem hx
end Phase72
