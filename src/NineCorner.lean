module
public import NineTwo
public import NineFrame
public import NineOut
@[expose] public section


/-!
There is no need to search over completions of the 13 by 9 block.
The special row must lie both inside and outside the nine rows selected
by the two high columns.
-/
namespace Nine
open Z15 Deletion
variable {M : Mat} {a b z w : I}

theorem special_in (h : Regular M 11 11) (f : Frame M a b)
    (g : Frame (transpose M) z w) {x : I}
    (hx : x ∈ others a b) (six : row M (common M a b) x = 6) :
    x ∈ common (transpose M) z w := by
  let R := common (transpose M) z w
  let C := tripleCols M a b x
  have lc : C.length = 6 := (count_bit M (common M a b) x).symm.trans six
  have lr : R.length = 9 := g.len
  have rows : R ⊆ others a b := by
    intro i hi
    have m : M i z = true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hi).2).1
    obtain ⟨az,bz⟩ := f.miss z g.left
    exact memOthers.mpr ⟨fun eq => Bool.noConfusion ((eq ▸ m : M a z = true).symm.trans az),
      fun eq => Bool.noConfusion ((eq ▸ m : M b z = true).symm.trans bz)⟩
  have cols : C ⊆ others z w := by
    intro j hj
    have m : M a j = true := ((Bool.and_eq_true _ _).mp
        (List.mem_filter.mp (List.mem_filter.mp hj).1).2).1
    exact memOthers.mpr ⟨fun eq => Bool.noConfusion ((eq ▸ m : M a z = true).symm.trans
        (f.miss z g.left).1),fun eq => Bool.noConfusion ((eq ▸ m : M a w = true).symm.trans
        (f.miss w g.right).1)⟩
  apply Classical.byContradiction
  intro notin
  have low := upper (s:=C) (f:=fun _ => 5) (g:=col M R)
    (fun j hj => g.five j (cols hj))
  have high := upper (s:=R) (f:=row M C) (g:=fun _ => 3) (by
    intro i hi
    have ne : x ≠ i := fun e => notin (e.symm ▸ hi)
    unfold C tripleCols
    rw [filter_row]
    exact (pair_residual h.1.1 f.ne) x hx i (rows hi) ne)
  rw [tot_const,lc,←mass] at low
  rw [tot_const,lr] at high
  omega

theorem no_frames (h : Regular M 11 11) (f : Frame M a b)
    (g : Frame (transpose M) z w) : False := by
  obtain ⟨_,x,hx,six,norm⟩ := six_fives (project_core h f.ne f.len) (Nat.le_of_eq f.mass66.symm)
  obtain ⟨az,bz⟩ := f.miss z g.left
  obtain ⟨aw,bw⟩ := f.miss w g.right
  have ord : ∀ i ∈ others a b, i ∉ common (transpose M) z w → 10 ≤ row M allLines i := by
    intro i _ notin
    have bound := h.2.1.1 i
    have not9 : row M allLines i ≠ 9 := fun eq => notin (g.useLow i eq)
    omega
  exact special_out h f.ne g.ne f.left f.right g.left g.right f.len g.len az aw bz bw ord norm
    (special_in h f g hx six)

/-- The neighbor-sum condition alone rules out the entire degree-11 case. -/
theorem impossible_both (h : Regular M 11 11) (r : Rule M) (s : Rule (transpose M)) :
    False := by
  obtain ⟨c,d⟩ := two_each h r s
  obtain ⟨a,b,f⟩ := frame h r c d
  obtain ⟨z,w,g⟩ := frame (trans h) s d c
  exact no_frames h f g

theorem one_bad (h : Regular M 11 11) :
    ∃ N, (N = M ∨ N = transpose M) ∧ Regular N 11 11 ∧ ¬ Rule N := by
  by_cases p : Rule M
  · exact ⟨transpose M,Or.inr rfl,trans h,impossible_both h p⟩
  · exact ⟨M,Or.inl rfl,h,p⟩

theorem exclude_eleven_of_rule
    (r : ∀ M, Regular M 11 11 → Rule M) : ¬ ∃ M, Regular M 11 11 := by
  rintro ⟨A,a⟩
  exact impossible_both a (r A a) (r _ (trans a))
end Nine
#print axioms Nine.impossible_both
#print axioms Nine.one_bad
#print axioms Nine.exclude_eleven_of_rule
