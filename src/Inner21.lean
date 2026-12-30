module
public import PrefixProof
public import JoinAll21
public import ShortList21
@[expose] public section


/-! Coverage has no premise about any exterior search or any earlier table. -/
namespace Review74
open Phase72 Phase73 Review72
theorem covered21 (T : List Nat) (opt : Optimal (3::12::21::T))
    (h : go (fun l => decide (l = 3::12::21::T)) 14 [] rowPool 40 = true) :
    3::12::21::T ∈ Exterior21.least21 := by
  obtain ⟨d,S,Y,rfl,hy,seq,ord,sub⟩ := cut21 T opt h
  have p := present21 d S Y opt h seq ord sub
  obtain ⟨_,_,cap,tr⟩ := facts21 (d::(S ++ Y)) h
  exact shortlist21 _ (joined21 _ Y p hy cap) tr opt

theorem block21_of_exterior
    (outside : ∀ U ∈ Exterior21.least21, fastFinish U = false)
    (x : Node) (hx : x ∈ frontier 11 3 root) (eq : x.rows = [3,12,21]) :
    Blocked 11 x := by
  intro L opt path hit
  have h := (frontier_eq (fun l => decide (l = L)) 11 3 root).symm.trans
    (List.any_eq_true.mpr ⟨x,hx,path⟩)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact Bool.false_ne_true ((outside _ (covered21 T opt h)).symm.trans hit)

end Review74
#check @Review74.covered21
#print axioms Review74.covered21
#print axioms Review74.block21_of_exterior
