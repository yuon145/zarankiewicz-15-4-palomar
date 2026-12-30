module
public import Best
public import PermCut
public import TailPerm
public import TailCut
public import Adaptive
@[expose] public section


/-! A necessary list of five prefixes for globally least representatives.
    This does not assert that the other search jobs compute false. -/
namespace Review72
open Phase72 Z15 Deletion

def five : List (List Nat) :=
  [[3,5,24], [3,5,25], [3,12,19], [3,12,21], [3,12,48]]

theorem five_size : five.length = 5 ∧ five.Nodup ∧ ∀ p ∈ five, p ∈ twelve := by
  decide +kernel

theorem split_twelve (p : List Nat) (hp : p ∈ twelve) :
    p ∈ five ∨ p = [3,5,26] ∨ p = [3,12,49] ∨
    p = [3,5,28] ∨ p = [3,12,17] ∨ p = [3,12,20] ∨ p = [3,12,28] ∨ p = [3,12,52] := by
  revert p
  decide +kernel

theorem optimal_five (N : Mat) (sm : Small N) (ord : Ordered N) (hd : DeletedBound129 N)
    (opt : Optimal (Z N)) :
    ∃ x ∈ frontier 11 3 root, x.rows ∈ five ∧ solve fastFinish 11 x = true ∧
      ∃ U, Z N = x.rows ++ U := by
  obtain ⟨x,hx,hp,found,U,eq⟩ := ordered_prefix N sm ord hd
  have hp' : x.rows ∈ twelve := by
    rcases cases_twelve _ hp with good | h | h
    · exact good
    · rw [h] at eq
      obtain ⟨l,w,b,g,c,t⟩ := rigid_tail N sm ord hd 5 56 U (by decide) (by decide) eq
      exact False.elim (no56 _ l w b g c t)
    · rw [h] at eq
      obtain ⟨l,w,b,g,c,_⟩ := rigid_tail N sm ord hd 12 112 U (by decide) (by decide) eq
      exact False.elim (no112 _ l w b g c)
  obtain ⟨M,A,B,R,C,hr,hc,len,best,repr⟩ := opt
  rcases split_twelve _ hp' with ok | h | h | other
  · exact ⟨x,hx,ok,found,U,eq⟩
  · rw [h] at eq
    exact False.elim (tail26_perm M A B R C hr hc len best U (repr.trans eq)
      (tail26 N sm ord hd U eq))
  · rw [h] at eq
    exact False.elim (tail49_perm M A B R C hr hc len best U (repr.trans eq)
      (tail49 N sm ord hd U eq))
  · exact False.elim (perm_cut M A B R C hr hc len best _ U (repr.trans eq) other)

theorem exclude_five (d : ∀ M, NoFour M → DeletedBound129 M)
    (jobs : ∀ p ∈ five, job p) : ¬ ∃ M, Small M := by
  intro h
  obtain ⟨N,sm,ord,opt⟩ := choose_optimal h
  obtain ⟨x,hx,p,found,_⟩ := optimal_five N sm ord (d N sm.1.1) opt
  exact Bool.noConfusion ((jobs x.rows p x hx rfl).symm.trans found)

theorem job_by_partitions (p : List Nat) (n k : Nat) (dep : n+k = 11) :
    job p ↔ ∀ x ∈ frontier 11 3 root, x.rows = p →
      ∀ y ∈ frontier n k x, Closed n y := by
  have e : ∀ x, solve fastFinish 11 x = false ↔
      ∀ y ∈ frontier n k x, Closed n y := by
    intro x
    rw [← dep,solve_partition]
    simp only [closed_iff]
  unfold job
  simp only [e]

theorem exclude_subjobs (d : ∀ M, NoFour M → DeletedBound129 M)
    (n k : Nat) (dep : n+k = 11)
    (jobs : ∀ x ∈ frontier 11 3 root, x.rows ∈ five →
        ∀ y ∈ frontier n k x, Closed n y) : ¬ ∃ M, Small M := by
  apply exclude_five d
  intro p hp
  apply (job_by_partitions p n k dep).mpr
  intro x hx he
  exact jobs x hx (he.symm ▸ hp)

end Review72
#print axioms Review72.optimal_five
#print axioms Review72.exclude_five
#print axioms Review72.exclude_subjobs
