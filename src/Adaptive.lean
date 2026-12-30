module
public import Parallel
@[expose] public section


/-! A certificate can switch between direct computation, a proof of
    impossibility, and exhaustive recursion at any depth. -/
namespace Review72
open Phase72

theorem solve_partition (n k : Nat) (x : Node) :
    solve fastFinish (n+k) x = false ↔
    ∀ y ∈ frontier n k x, solve fastFinish n y = false := by
  rw [solve,goTurbo_eq,← frontier_eq,List.any_eq_false]
  simp

inductive Closed : Nat → Node → Prop where
  | checked {n x} : solve fastFinish n x = false → Closed n x
  | branch {n x} : (∀ y ∈ children n x, Closed n y) → Closed (n+1) x

theorem closed_iff (n : Nat) (x : Node) : Closed n x ↔ solve fastFinish n x = false := by
  refine ⟨?_,Closed.checked⟩
  intro h
  induction h with
  | checked ok => exact ok
  | @branch m z _ ih =>
    apply (solve_partition m 1 z).mpr
    intro y hy
    apply ih y
    simpa [frontier] using hy

end Review72
