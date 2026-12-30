module
public import Fifth73
@[expose] public section


/-!
Audit of the residual obligations. The equivalences here concern Blocked
and the earlier jobs, not a converse to the matrix-to-search implication.
The explicit reachability result for the nineteen rejected words includes
both prior cut checks as well as the complete path to the blocked node.
-/
namespace Scope73
open Phase72 Review72 Phase73

theorem blocked_children_iff (n : Nat) (x : Node) :
    Blocked (n+1) x ↔ ∀ y ∈ children n x, Blocked n y := by
  refine ⟨?_,block_children n x⟩
  intro hx y hy zs opt child out
  have mem : y ∈ frontier n 1 x := by simpa [frontier] using hy
  apply hx zs opt _ out
  rw [solve,goTurbo_eq,← frontier_eq]
  exact List.any_eq_true.mpr ⟨y,mem,child⟩

def PreviousJobs : Prop :=
  ∀ x ∈ frontier 11 3 root, x.rows ∈ five →
    ∀ y ∈ children 10 x, y.rows ∉ cuts4 → Blocked 10 y

theorem previous_jobs_iff : PreviousJobs ↔ Others ∧ Last25 := by
  constructor
  · intro jobs
    refine ⟨fun x hx hf _ => jobs x hx hf, ?_⟩
    intro z hz _
    obtain ⟨y,hy,yy,yz⟩ := (actual41_mem z).mp hz
    obtain ⟨x,hx,xx,xy⟩ := (actual25_mem y).mp hy
    have f : x.rows ∈ five := by rw [xx]; decide +kernel
    have old : y.rows ∉ cuts4 := by rw [yy]; decide +kernel
    exact (blocked_children_iff 9 y).mp (jobs x hx f y xy old) z yz
  · rintro ⟨rest,last⟩
    exact combine73 rest last

theorem last25_children_iff : Last25 ↔
    ∀ z ∈ actual41, z.rows = [3,5,25,41,50] → ∀ w ∈ children 8 z, Blocked 8 w := by
  constructor
  · exact fun h z hz he => (blocked_children_iff 8 z).mp (h z hz he)
  · exact fun h z hz he => (blocked_children_iff 8 z).mpr (h z hz he)

theorem nineteen_paths :
    ∀ p ∈ (actual41.map Node.rows).filter (fun p => p != [3,5,25,41,50]),
      ∃ x ∈ frontier 11 3 root, x.rows = [3,5,25] ∧ x.rows ∈ five ∧
      ∃ y ∈ children 10 x, y.rows = [3,5,25,41] ∧ y.rows ∉ cuts4 ∧ y.rows ∉ cuts73 ∧
      ∃ z ∈ children 9 y, z.rows = p ∧ Blocked 9 z := by
  intro p hp
  obtain ⟨mem,no⟩ := List.mem_filter.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨y,hy,yy,yz⟩ := (actual41_mem z).mp hz
  obtain ⟨x,hx,xx,xy⟩ := (actual25_mem y).mp hy
  refine ⟨x,hx,xx,?_,y,xy,yy,?_,?_,z,yz,rfl,nineteen_blocked z hz ?_⟩
  · rw [xx]; decide +kernel
  · rw [yy]; decide +kernel
  · rw [yy]; decide +kernel
  · simpa using no

end Scope73

#print axioms Scope73.blocked_children_iff
#print axioms Scope73.previous_jobs_iff
#print axioms Scope73.last25_children_iff
#print axioms Scope73.nineteen_paths
