module
public import Bridge8
public import Canon8
public import Split8
public import GraphDefs8
public import RootDef8
@[expose] public section


/-!
Reduce coverage to the certified initial tables and their search trees.
The roots argument here is an explicit proof obligation. The final
module applies these theorems to the assembled table and tree proofs.
-/
namespace EightB

theorem complete_inner
    (roots : ∀ P ∈ tops, ∃ D, start8 P D ∧ Complete P D (17 - 2*P.length))
    {W : List Nat} {k : Nat} (v : Valid W k) (o : Optimal W) (s : Sorted W) :
    EndOK W k := by
  obtain ⟨P,X,Z,rfl,hp,_,hx,hz,_,enough⟩ := split8 v s o
  obtain ⟨D,starts,done⟩ := roots P hp
  apply done X Z k v o s hx hz enough
  intro m hm
  have sub := List.sublist_append_left (P++X) Z
  have atX := List.singleton_sublist.mpr hm
  have bd := v.bd m (sub.subset (List.mem_append.mpr (Or.inr hm)))
  apply starts ⟨m,bd⟩ (hx m hm)
  · intro x h
    exact v.pair x m (((List.singleton_sublist.mpr h).append atX).trans sub)
  · apply List.pairwise_iff_forall_sublist.mpr
    intro x y h
    exact v.triple x y m ((h.append atX).trans sub)

theorem coverage_of_roots
    (roots : ∀ P ∈ tops, ∃ D, start8 P D ∧ Complete P D (17 - 2*P.length)) :
    CloseTail.Coverage := by
  intro M a k h
  obtain ⟨R,C,pr,pcol,o,s⟩ := choose_optimal M a k h
  have v := valid_of_inner h R C pr pcol
  obtain ⟨V,Q,pv,pq,hit⟩ := complete_inner roots v o s
  obtain ⟨R',C',r,c,mem⟩ := rotate_listed M R C k V Q (pcol.length_eq.trans h.1) pv pq hit
  exact ⟨R',C',r.trans pr,c.trans pcol,mem⟩

theorem exclude_ten_of_roots
    (roots : ∀ P ∈ tops, ∃ D, start8 P D ∧ Complete P D (17 - 2*P.length)) :
    ¬ ∃ M, Deletion.Regular M 10 10 :=
  CloseTail.exclude_ten_of_coverage (coverage_of_roots roots)

end EightB
#print axioms EightB.coverage_of_roots
#print axioms EightB.exclude_ten_of_roots
