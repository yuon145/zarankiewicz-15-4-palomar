module
public import Runner
@[expose] public section


/-! Partition exactly the first k levels of go. Equality holds for any
continuation and depth. Tasks affect evaluation order only. -/
namespace Phase72
open Z15Review71

structure Node where
  rows : List Nat
  pool : List Nat
  left : Nat

def root : Node := ⟨[], rowPool, 40⟩

def children (n : Nat) (x : Node) : List Node :=
  let B := bad x.rows
  let T := tie x.rows
  (x.pool.filter (fun m =>
    decide (pc 8 m * (n + 1) ≤ x.left) &&
    decide (m &&& B = 0) &&
    decide (((m >>> 1) &&& not32 m &&& T) = 0))).map (fun m =>
      ⟨x.rows ++ [m], nextRowsFast x.rows x.pool m n x.left, x.left - pc 8 m⟩)

def frontier (n : Nat) : Nat → Node → List Node
  | 0, x => [x]
  | k+1, x => (children (n+k) x).flatMap (frontier n k)

def solve (done : List Nat → Bool) (n : Nat) (x : Node) :=
  goTurbo done n x.rows x.pool x.left

theorem frontier_eq (done : List Nat → Bool) (n k : Nat) (x : Node) :
    (frontier n k x).any (solve done n) = go done (n+k) x.rows x.pool x.left := by
  induction k generalizing x with
  | zero => simp [frontier,solve,goTurbo_eq]
  | succ k ih =>
    rw [frontier,List.any_flatMap,Nat.add_succ,go]
    simp only [ih,children,List.any_map,List.any_filter,Function.comp_apply,nextRowsFast_eq,
      Bool.and_assoc]

def parallelAny (L : List Node) (f : Node → Bool) : Bool :=
  (L.map fun x => Task.spawn fun _ => f x).any fun t => t.get

theorem parallel_eq (L : List Node) (f : Node → Bool) : parallelAny L f = L.any f := by
  rw [parallelAny,List.any_map]
  rfl

def runSplit (k n : Nat) :=
  parallelAny (frontier n k root) (solve fastFinish n)

theorem runSplit_eq (k n : Nat) : runSplit k n = runSearch (n+k) := by
  rw [runSplit,parallel_eq,frontier_eq,runSearch,goTurbo_eq]
  rfl

theorem split_search : runSplit 4 10 = search := by
  rw [runSplit_eq]
  exact runSearch_eq

end Phase72
