module
public import GraphCounts
public import Distinct73
@[expose] public section


/-! The 3,4,4 ordinary low classes are simple graphs on bits 3..7.
Classes A,B have no common edge, and neither do A,C. Conversely,
classes B,C MUST overlap, by counting their union with A. -/
namespace Scope73
open Phase72 Phase73 Review73 Z15Review71 Phase72.DM

def edgeList (T : List Nat) (j : Nat) := (classRows T j).map (fun x => x / 8)
def tenEdges : List Nat := [3,5,6,9,10,12,17,18,20,24]

def anchor (j : Nat) := if j = 1 then 3 else 5

set_option maxHeartbeats 2000000 in
private theorem anchor_eq : ∀ x : Fin 256, pc 8 x.val = 3 →
    bit x.val 0 + bit x.val 1 + bit x.val 2 ≤ 1 →
    ∀ j ∈ [1,2], x.val.testBit 0 = true ∨ x.val.testBit j = true →
      x.val / 8 ∈ tenEdges ∧
      (anchor j ||| x.val) = (x.val / 8 * 8 + anchor j) ∧
      pc 8 (anchor j ||| x.val) < 5 := by decide +kernel

theorem graph_edges (T : List Nat) (g : GraphCounts T) (j : Nat) (hj : j ∈ [1,2]) :
    (edgeList T 0 ++ edgeList T j).Nodup ∧ (edgeList T 0 ++ edgeList T j) ⊆ tenEdges := by
  let A := classRows T 0
  let B := classRows T 1
  let C := classRows T 2
  let R := A ++ classRows T j
  obtain ⟨s,_,p⟩ := g.split
  have sub : R.Sublist (A ++ B ++ C ++ [s]) := by
    apply List.Sublist.trans _ (List.sublist_append_left _ [s])
    rcases (show j = 1 ∨ j = 2 by simpa using hj) with e | e
    · rw [show R = A ++ B by simp [R,B,e]]
      exact List.sublist_append_left _ _
    · rw [show R = A ++ C by simp [R,C,e]]
      exact (List.sublist_append_left _ _).append (List.Sublist.refl C)
  have symm : ∀ {x y}, GoodPair x y → GoodPair y x := by
    intro x y h
    unfold GoodPair at *
    rw [Nat.or_assoc,Nat.or_comm y x,← Nat.or_assoc,Nat.or_assoc 5,
      Nat.or_comm y x,← Nat.or_assoc]
    exact h
  have pair : T.Pairwise GoodPair := by
    apply List.pairwise_of_forall_sublist
    intro a b h
    exact ⟨g.tr 3 a b ((h.cons 5).cons_cons 3),g.tr 5 a b ((h.cons_cons 5).cons 3)⟩
  have pairs : R.Pairwise GoodPair := ((p.pairwise_iff symm).mpr pair).sublist sub
  have facts (x : Nat) (hx : x ∈ R) :
      x / 8 ∈ tenEdges ∧ (anchor j ||| x) = (x / 8 * 8 + anchor j) ∧
      pc 8 (anchor j ||| x) < 5 := by
    have h := p.subset (sub.subset hx)
    apply anchor_eq ⟨x,g.bd x h⟩ (g.wt x h) (g.low x h) j hj
    rcases List.mem_append.mp hx with a | b
    · exact Or.inl (List.mem_filter.mp a).2
    · exact Or.inr (List.mem_filter.mp b).2
  have eq : edgeList T 0 ++ edgeList T j = R.map (fun m => m/8) := by
    simp [edgeList,R,A]
  rw [eq]
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pairs
    intro x y hx hy hxy same
    have cap : 5 ≤ pc 8 (anchor j ||| x ||| y) := by
      unfold anchor
      split
      · exact hxy.1
      · exact hxy.2
    obtain ⟨_,ex,_⟩ := facts x hx
    obtain ⟨_,ey,lt⟩ := facts y hy
    rw [ex,same,← ey,Nat.or_assoc,Nat.or_self] at cap
    exact Nat.not_le.mpr lt cap
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact (facts x hx).1

theorem overlap_BC (T : List Nat) (g : GraphCounts T) :
    ∃ e ∈ edgeList T 1, e ∈ edgeList T 2 := by
  obtain ⟨ab,h1⟩ := graph_edges T g 1 (by decide)
  obtain ⟨ac,h2⟩ := graph_edges T g 2 (by decide)
  obtain ⟨_,c,disj⟩ := List.nodup_append.mp ac
  apply Classical.byContradiction
  intro no
  have nd : (edgeList T 0 ++ edgeList T 1 ++ edgeList T 2).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ab,c,?_⟩
    intro x hx y hy eq
    subst y
    rcases List.mem_append.mp hx with a | b
    · exact disj x a x hy rfl
    · exact no ⟨x,b,hy⟩
  have sub : (edgeList T 0 ++ edgeList T 1 ++ edgeList T 2) ⊆ tenEdges := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact h1 h
    · exact h2 (List.mem_append_right _ h)
  have sz := nd.length_le_of_subset sub
  simp only [List.length_append,edgeList,List.length_map,g.sizeA,g.sizeB,g.sizeC] at sz
  exact (by decide : ¬ 3+4+4 ≤ tenEdges.length) sz

end Scope73
#print axioms Scope73.graph_edges
#print axioms Scope73.overlap_BC
