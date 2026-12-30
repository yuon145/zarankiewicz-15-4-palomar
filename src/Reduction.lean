module
public import MatrixPath
@[expose] public section


/-! A one-way reduction suffices. The search may accept a superset of
matrix witnesses. Its negative value is not asserted in this file. -/
namespace Phase72
open Z15 Deletion Z15Review71

def finish (U : List Nat) : Bool := extend 7 (front U) colPool (26 + cost 8 U)

noncomputable def search : Bool := go finish 14 [] rowPool 40

theorem ordered_search (M : Mat) (sm : Small M) (ord : Ordered M)
    (hd : DeletedBound129 M) : search = true := by
  obtain ⟨ha,s,t,cs⟩ := ord
  obtain ⟨safe,hw⟩ := sm.1
  obtain ⟨b,lo,cols,cap⟩ := inner_limits M safe hw hd ha
  obtain ⟨len,ob,ol⟩ := outer_limits M hw hd ha
  have out := extend_complete (front (Z M)) (O M) cs ob ol (matrix_quads M ha safe)
    (26 + cost 8 (Z M)) (Nat.le_of_eq (outer_target M ha hw).symm)
  rw [len] at out
  have h := go_complete finish (Z M) s b lo t cols (matrix_triples M ha safe) cap out
  rw [show (Z M).length = 14 by rw [Z,List.length_map,lenErase]] at h
  exact h

theorem exclude_small_of_deleted (d : ∀ M, NoFour M → DeletedBound129 M)
    (computed : search = false) : ¬ ∃ M, Small M := by
  intro h
  obtain ⟨M,s,o⟩ := ordered_iff.mp h
  have a := ordered_search M s o (d M s.1.1)
  exact Bool.noConfusion (computed.symm.trans a)

end Phase72
