module
public import Fifth73
public import Force52
public import Short19
public import Join19
public import All19
@[expose] public section


/-! No specific Node state is guessed. A marked path through the actual
frontier gives a marked path at root. The inner reduction has no premise
about the exterior certificates. -/
namespace Phase74
open Phase72 Phase73 Review72

theorem covered19 (T : List Nat) (opt : Optimal (3::12::19::T))
    (h : go (fun l => decide (l = 3::12::19::T)) 14 [] rowPool 40 = true) :
    3::12::19::T ∈ listed19 := by
  have sz := (facts19 T h).1
  have parts : ∃ d e f U, T = d :: e :: f :: U := by
    clear opt h
    cases T with
    | nil => simp at sz
    | cons d T =>
      cases T with
      | nil => simp at sz
      | cons e T =>
        cases T with
        | nil => simp at sz
        | cons f U => exact ⟨d,e,f,U,rfl⟩
  obtain ⟨d,e,f,U,rfl⟩ := parts
  obtain ⟨rfl,rfl,rfl⟩ := force52 d e f U opt h
  obtain ⟨A,B,C,g⟩ := split19 U h
  have mem := included19 g
  rw [seen19] at mem
  exact short19_sound _ mem opt g.triple

theorem block19 (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,12,19]) : Blocked 11 x := by
  intro L opt path hit
  have h := (frontier_eq (fun l => decide (l = L)) 11 3 root).symm.trans
    (List.any_eq_true.mpr ⟨x,hx,path⟩)
  rw [solve,goTurbo_eq] at path
  obtain ⟨⟨T,e⟩,_⟩ := go_marked _ _ _ _ _ path (fun _ => true) rfl
  rw [eq] at e
  subst L
  exact Bool.false_ne_true ((outside19 _ (covered19 T opt h)).symm.trans hit)

theorem all19_children (x : Node) (hx : x ∈ frontier 11 3 root)
    (eq : x.rows = [3,12,19]) (y : Node) (hy : y ∈ children 10 x) : Blocked 10 y := by
  intro L opt path hit
  have step : y ∈ frontier 10 1 x := by simpa [frontier] using hy
  apply block19 x hx eq L opt _ hit
  rw [solve,goTurbo_eq]
  exact (frontier_eq _ 10 1 x).symm.trans (List.any_eq_true.mpr ⟨y,step,path⟩)

def threeLeft : List (List Nat) := [[3,5,24],[3,12,21],[3,12,48]]

def Remaining74 : Prop :=
  ∀ x ∈ frontier 11 3 root, x.rows ∈ threeLeft →
    ∀ y ∈ children 10 x, y.rows ∉ cuts4 → Blocked 10 y

theorem others_iff : Phase73.Others ↔ Remaining74 := by
  constructor
  · intro jobs x hx mem
    have sub : ∀ v ∈ threeLeft, v ∈ five ∧ v ≠ [3,5,25] := by decide +kernel
    exact jobs x hx (sub _ mem).1 (sub _ mem).2
  · intro jobs x hx mem ne y hy cut
    have sub : ∀ v ∈ five, v ≠ [3,5,25] → v = [3,12,19] ∨ v ∈ threeLeft := by decide +kernel
    rcases sub _ mem ne with eq|left
    · exact all19_children x hx eq y hy
    · exact jobs x hx left y hy cut

end Phase74
#check @Phase74.block19
#print axioms Phase74.covered19
#print axioms Phase74.block19
#print axioms Phase74.others_iff
