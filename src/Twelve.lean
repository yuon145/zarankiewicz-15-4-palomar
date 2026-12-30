module
public import LastTwo
public import Frame
@[expose] public section


namespace Phase72
open Z15 Deletion

def twelve : List (List Nat) :=
  [[3,5,24],[3,5,25],[3,5,26],[3,5,28],
   [3,12,17],[3,12,19],[3,12,20],[3,12,21],[3,12,28],[3,12,48],[3,12,49],[3,12,52]]

theorem twelve_size : twelve.length = 12 ∧ twelve.Nodup := by decide +kernel

theorem cases_twelve (p : List Nat) (hp : p ∈ firstThree.tail) :
    p ∈ twelve ∨ p = [3,5,56] ∨ p = [3,12,112] := by
  simp only [firstThree,List.tail_cons,List.mem_cons,List.not_mem_nil,or_false] at hp
  simp only [twelve,List.mem_cons,List.not_mem_nil,or_false]
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

theorem ordered_twelve (M : Mat) (sm : Small M) (ord : Ordered M) (hd : DeletedBound129 M) :
    ∃ x ∈ frontier 11 3 root, x.rows ∈ twelve ∧ solve fastFinish 11 x = true := by
  obtain ⟨x,hx,p,ok,U,eq⟩ := ordered_prefix M sm ord hd
  rcases cases_twelve _ p with good | h | h
  · exact ⟨x,hx,good,ok⟩
  · rw [h] at eq
    obtain ⟨l,w,b,g,c,t⟩ := rigid_tail M sm ord hd 5 56 U (by decide) (by decide) eq
    exact False.elim (no56 _ l w b g c t)
  · rw [h] at eq
    obtain ⟨l,w,b,g,c,_⟩ := rigid_tail M sm ord hd 12 112 U (by decide) (by decide) eq
    exact False.elim (no112 _ l w b g c)

def job (p : List Nat) : Prop :=
  ∀ x ∈ frontier 11 3 root, x.rows = p → solve fastFinish 11 x = false

theorem exclude_of_twelve (d : ∀ M, NoFour M → DeletedBound129 M)
    (jobs : ∀ p ∈ twelve, job p) : ¬ ∃ M, Small M := by
  intro h
  obtain ⟨M,sm,ord⟩ := ordered_iff.mp h
  obtain ⟨x,hx,p,ok⟩ := ordered_twelve M sm ord (d M sm.1.1)
  exact Bool.noConfusion ((jobs x.rows p x hx rfl).symm.trans ok)

end Phase72
