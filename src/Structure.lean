module
public import Deletion
@[expose] public section


namespace Deletion
open Z15

theorem fourItems {α : Type} {R : List α} (h : R.length = 4) :
    ∃ a b x y, R = [a,b,x,y] := by
  cases R with
  | nil => simp at h
  | cons a R =>
    cases R with
    | nil => simp at h
    | cons b R =>
      cases R with
      | nil => simp at h
      | cons x R =>
        cases R with
        | nil => simp at h
        | cons y R =>
          simp only [List.length_cons] at h
          have e : R = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨a,b,x,y,by rw [e]⟩

theorem inFour (M : Mat) (a b x y j : I) :
    j ∈ (tripleCols M a b x).filter (M y) ↔
    M a j = true ∧ M b j = true ∧ M x j = true ∧ M y j = true := by
  simp only [tripleCols, common, List.mem_filter, memAll, Bool.and_eq_true, true_and, and_assoc]

/-- All sets of four rows and four columns, in any positions. -/
theorem noFour_iff_rect (M : Mat) : NoFour M ↔ ¬ HasRect M := by
  rw [noFour_iff]
  constructor
  · rintro h ⟨R,C,nr,nc,lr,lc,hits⟩
    obtain ⟨a,b,x,y,rfl⟩ := fourItems lr
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at nr
    have cap := h a b x y nr.1.1 (Ne.symm nr.1.2.1) (Ne.symm nr.2.1.1)
      (Ne.symm nr.1.2.2) (Ne.symm nr.2.1.2) nr.2.2.1
    have sub : C ⊆ (tripleCols M a b x).filter (M y) := by
      intro j hj
      exact (inFour M a b x y j).mpr ⟨hits a (by simp) j hj, hits b (by simp) j hj,
        hits x (by simp) j hj, hits y (by simp) j hj⟩
    have := nc.length_le_of_subset sub
    omega
  · intro h a b x y ab xa xb ya yb xy
    apply Nat.le_of_not_gt
    intro big
    let C := (tripleCols M a b x).filter (M y)
    have nd : C.Nodup := List.filter_sublist.nodup
      (List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll))
    have low : 4 ≤ C.length := big
    apply h
    refine ⟨[a,b,x,y],C.take 4,?_,(List.take_sublist _ _).nodup nd,rfl,?_,?_⟩
    · simp [ab,Ne.symm xa,Ne.symm xb,Ne.symm ya,Ne.symm yb,xy]
    · rw [List.length_take, Nat.min_eq_left low]
    · intro i hi j hj
      obtain ⟨ha,hb,hx,hy⟩ := (inFour M a b x y j).mp (List.mem_of_mem_take hj)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption

theorem weight_list (M : Mat) : weight M = rawWeight M := rfl

theorem list_upper_iff : Bound 15 145 ↔ ¬ (∃ M : Mat, NoFour M ∧ weight M = 146) := by
  rw [← upper_iff_no_146]
  simp only [Bound, noFour_iff_rect, weight_list]

def transpose (M : Mat) : Mat := fun r c => M c r

theorem safe_transpose (M : Mat) (safe : NoFour M) : NoFour (transpose M) := by
  apply (noFour_iff_rect _).mpr
  rintro ⟨R,C,nr,nc,lr,lc,e⟩
  exact (noFour_iff_rect M).mp safe ⟨C,R,nc,nr,lc,lr,fun c hc r hr => e r hr c hc⟩

theorem count_transpose (M : Mat) : weight (transpose M) = weight M :=
  (mass M allLines allLines).symm

/-- Normalize a counterexample by transposing only if a column of degree eight occurs. -/
theorem normalize (h14 : Bound 14 129) (M : Mat) (safe : NoFour M) (hw : weight M = 146) :
    ∃ N : Mat, (N = M ∨ N = transpose M) ∧ NoFour N ∧ weight N = 146 ∧
      DeletedBound129 N ∧ (∀ i, 8 ≤ row N allLines i) ∧ ColumnMin9 N := by
  have hd := deleted_of_14 h14 M ((noFour_iff_rect _).mp safe)
  obtain ⟨hr,hc⟩ := minimum_eight M hw hd
  by_cases e : ∃ j, col M allLines j = 8
  · obtain ⟨j,hj⟩ := e
    have st := safe_transpose M safe
    have ht := (count_transpose M).trans hw
    have dt := deleted_of_14 h14 _ ((noFour_iff_rect _).mp st)
    exact ⟨transpose M,Or.inr rfl,st,ht,dt,hc,(eight_pivot _ ht dt j hj).1⟩
  · refine ⟨M,Or.inl rfl,safe,hw,hd,hr,?_⟩
    intro j
    have ne : col M allLines j ≠ 8 := fun he => e ⟨j, he⟩
    have := hc j
    omega

end Deletion
