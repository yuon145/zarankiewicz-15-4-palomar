module
public import Guided
@[expose] public section


/-! Generated rejection witnesses; only the fully checked permutations
are used. Node cardinalities are not assumed. -/
namespace Review72
open Phase72 Deletion Z15

def cuts4 : List (List Nat) :=
  [[3,5,24,44],
   [3,5,24,100],
   [3,5,25,44],
   [3,5,25,100],
   [3,12,21,35],
   [3,12,21,41],
   [3,12,21,44],
   [3,12,21,52],
   [3,12,21,56],
   [3,12,21,100],
   [3,12,21,104],
   [3,12,48,65],
   [3,12,48,68],
   [3,12,48,76],
   [3,12,48,80],
   [3,12,48,81],
   [3,12,48,84],
   [3,12,48,112],
   [3,12,48,196],
   [3,12,48,208]]

theorem block_four (n : Nat) (x : Node) (h : x.rows ∈ cuts4) : Blocked n x := by
  simp only [cuts4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · apply block_improved n x [1,0,2,3] [0,2,1,3,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [0,2,1,3,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [0,2,1,3,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [0,2,1,3,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,1,3,2] [0,1,2,3,5,4,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,1,3,2] [0,1,2,3,6,4,5,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,1,3,2] [0,1,2,3,6,4,5,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,2,1,3] [0,1,4,5,2,3,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,2,1,3] [0,1,4,5,2,3,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,2,1,3] [0,1,4,5,2,3,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [1,0,2,3] [2,3,0,1,4,5,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel
  · apply block_improved n x [0,2,1,3] [0,1,4,5,2,3,6,7]
    all_goals first | decide +kernel | rw [h]; decide +kernel

theorem exclude_after_cuts (d : ∀ M, NoFour M → DeletedBound129 M)
    (jobs : ∀ x ∈ frontier 11 3 root, x.rows ∈ five →
      ∀ y ∈ children 10 x, y.rows ∉ cuts4 → Blocked 10 y) :
    ¬ ∃ M, Small M := by
  apply exclude_guided d
  intro x hx hf
  apply block_children
  intro y hy
  by_cases mem : y.rows ∈ cuts4
  · exact block_four 10 y mem
  · exact jobs x hx hf y hy mem

end Review72
#print axioms Review72.block_four
#print axioms Review72.exclude_after_cuts
