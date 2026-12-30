module
public import MThirteen
public import MRule
public import MGrid
@[expose] public section

/-!
Only a reduction for the remaining branch. When an orientation with
maximum 12 has the extremal sum 34 at every pivot, changing orientation
is essential. Looking only at a fixed pivot would not justify the cut.
-/
namespace Middle
open Z15 Deletion Nine

theorem flip {M : Mat} {l d : Nat} (h : Regular M l d) : Regular (transpose M) l d := by
  refine ⟨⟨safe_transpose M h.1.1,(count_transpose M).trans h.1.2⟩,⟨h.2.1.2,h.2.1.1⟩,?_,⟨h.2.2.2.2,h.2.2.2.1⟩⟩
  exact fun a => h.2.2.1 ⟨a.2,a.1⟩

theorem max_row {M : Mat} {d : Nat} (h : Regular M d d) :
    (∃ i, row M allLines i = d) ∨ (∃ j, col M allLines j = d) := by
  apply Classical.byContradiction
  intro no
  apply h.2.2.1
  constructor
  · intro i
    have n : row M allLines i ≠ d := fun e => no (.inl ⟨i,e⟩)
    have := h.2.2.2.1 i
    omega
  · intro j
    have n : col M allLines j ≠ d := fun e => no (.inr ⟨j,e⟩)
    have := h.2.2.2.2 j
    omega

theorem conflict {M : Mat} (h : Regular M 12 12) (s : Strong M)
    (t : Strong (transpose M)) (a : I) (ha : row M allLines a = 12) : False := by
  obtain ⟨z,u,v,zu,zv,uv,az,au,av,cz,lx,sat⟩ := rigid h s a ha
  obtain ⟨x,y,ax,ay,xy,xz,yz,ly,_⟩ := named (flip h) t z cz a az
  exact no_cross h a x y z u v xy zu zv uv au av az xz yz
    (sat _ ax.symm xz).1 (sat _ ax.symm xz).2
    (sat _ ay.symm yz).1 (sat _ ay.symm yz).2 lx ly

theorem not_both {M : Mat} (h : Regular M 12 12)
    (s : Strong M) (t : Strong (transpose M)) : False := by
  rcases max_row h with ⟨a,ha⟩|⟨a,ha⟩
  · exact conflict h s t a ha
  · exact conflict (flip h) t s a ha

def Dense (M : Mat) : Prop :=
  ∃ a : I, ∃ C : List I, C.Nodup ∧ C.length = 12 ∧
    (∀ j ∈ C, M a j = true) ∧ 101 ≤ total (rest a) (row M C)

theorem slack {M : Mat} (h : Regular M 12 12) (bad : ¬ Strong M) : Dense M := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro a hi
  have len : (inside M a).length = 12 := (count_bit M allLines a).symm.trans hi
  have small : ¬ 101 ≤ total (rest a) (row M (inside M a)) :=
    fun e => no ⟨a,inside M a,List.filter_sublist.nodup nodupAll,len,
      fun j hj => (List.mem_filter.mp hj).2,e⟩
  have w := h.1.2
  unfold weight at w
  rw [mass] at w
  have part : total (inside M a) (col M allLines) + total (outside M a) (col M allLines)
      = total allLines (col M allLines) := partition allLines (M a) (col M allLines)
  have eq := congr_total (L := inside M a)
    (f := col M allLines) (g := fun j => 1 + col M (rest a) j) (inside_incidence M a)
  rw [tot_add,tot_const,len,← mass M (rest a) (inside M a)] at eq
  omega

theorem dense12 {M : Mat} (h : Regular M 12 12) : Dense M ∨ Dense (transpose M) := by
  by_cases s : Strong M
  · exact .inr (slack (flip h) (not_both h s))
  · exact .inl (slack h s)

theorem dense {M : Mat} (h : Regular M 12 13) : Dense M ∨ Dense (transpose M) := by
  by_cases c : Cap M 12
  · exact dense12 ⟨h.1,h.2.1,h.2.2.1,c⟩
  · have h13 : Regular M 13 13 := ⟨h.1,h.2.1,c,h.2.2.2⟩
    rcases max_row h13 with ⟨a,ha⟩|⟨a,ha⟩
    · exact .inl ⟨a,case13 h13 a ha⟩
    · exact .inr ⟨a,case13 (flip h13) a ha⟩

def Eleven (M : Mat) : Prop :=
  ∃ a : I, ∃ C : List I, C.Nodup ∧ C.length = 11 ∧
    (∀ j ∈ C, M a j = true) ∧ 93 ≤ total (rest a) (row M C)

theorem drop_one {M : Mat} (h : Dense M) : Eleven M := by
  obtain ⟨a,C,n,len,occ,t⟩ := h
  rw [mass] at t
  by_cases low : ∃ j ∈ C, col M (rest a) j ≤ 8
  · obtain ⟨j,hj,lo⟩ := low
    refine ⟨a,C.erase j,n.erase j,by rw [List.length_erase_of_mem hj,len],
      fun i hi => occ i (List.mem_of_mem_erase hi),?_⟩
    rw [peel hj] at t
    rw [mass]
    omega
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil C (show C ≠ [] by intro e; simp [e] at len)
  have l : (C.erase j).length = 11 := by rw [List.length_erase_of_mem hj,len]
  refine ⟨a,C.erase j,n.erase j,l,fun i hi => occ i (List.mem_of_mem_erase hi),?_⟩
  have le := upper (s:=C.erase j) (f:=fun _ => 9) (g:=col M (rest a)) (by
    intro i hi
    exact Nat.le_of_not_gt fun e => low ⟨i,List.mem_of_mem_erase hi,by omega⟩)
  rw [tot_const,l] at le
  rw [mass]
  omega

theorem dense11 {M : Mat} (h : Regular M 12 13) : Eleven M ∨ Eleven (transpose M) :=
  (dense h).imp drop_one drop_one
end Middle
#print axioms Middle.not_both
#print axioms Middle.dense
#print axioms Middle.dense11
