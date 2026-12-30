module
public import Six73
public import GraphCounts
public import Listed
@[expose] public section


/- A reusable boundary: only coverage of the marked optimal paths and
   the precise fastFinish value for every listed word must be proved. -/
namespace Review73
open Phase72 Review72 Phase73

def Covered25 : Prop :=
  ∀ U : List Nat, Optimal (3::5::25::41::50::U) →
    go (fun L => decide (L = 3::5::25::41::50::U)) 14 [] rowPool 40 = true →
    (3::5::25::41::50::U) ∈ listed

theorem last25_of_coverage (inside : Covered25)
    (outside : ∀ L ∈ listed, fastFinish L = false) : Last25 := by
  intro z hz eq L opt path hit
  obtain ⟨y,hy,_,hyz⟩ := (actual41_mem z).mp hz
  obtain ⟨x,hx,_,hxy⟩ := (actual25_mem y).mp hy
  have main := to_root x y hx hxy _ (lift_step y z 9 hyz _ path)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨U,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact Bool.false_ne_true ((outside _ (inside U opt main)).symm.trans hit)

end Review73
#print axioms Review73.last25_of_coverage
