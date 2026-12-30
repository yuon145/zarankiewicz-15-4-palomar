module
public import NineCore
public import NineCap
public import NineFew
@[expose] public section

/-!
Once both sides have two vertices of degree eleven, the two length-eleven
lines must share exactly nine columns. The 13 by 9 rectangle has mass 66.
-/
namespace Nine
open Z15 Deletion
variable {M : Mat} {a b : I}
theorem two_lines (M : Mat) (c : (highs M).length = 2) :
    ∃ a b, a ≠ b ∧ row M allLines a = 11 ∧ row M allLines b = 11 := by
  have nd : (highs M).Nodup := List.filter_sublist.nodup nodupAll
  have p : ∃ a b, highs M = [a,b] := by
    match highs M,c with
    | [a,b],_ => exact ⟨a,b,rfl⟩
    | [],h => simp at h
    | [_],h => simp at h
    | _::_::_::_,h => simp at h
  obtain ⟨a,b,e⟩ := p
  refine ⟨a,b,?_,(mem_high M a).mp (by simp [e]),(mem_high M b).mp (by simp [e])⟩
  simpa [e] using nd

theorem rigid_high (h : Regular M 11 11) (r : Rule M)
    (two : (highs (transpose M)).length = 2) (ha : row M allLines a = 11) :
    (∀ j, col M allLines j = 11 → M a j = false) ∧
    (∀ j, col M allLines j = 9 → M a j = true) := by
  have hi := aug_high h.2.2.2.2 r a ha (out_four M a ha)
  let p := fun j => col M allLines j == 11
  let F := (outside M a).filter p
  have e : total allLines (aug M a) = 11 + F.length := by
    rw [aug_sum,ha,filter_count]
    rfl
  have sub : F ⊆ highs (transpose M) := by
    intro i hi'
    exact (mem_high _ _).mpr (beq_iff_eq.mp (List.mem_filter.mp hi').2)
  have nd : F.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  have le := nd.length_le_of_subset sub
  refine ⟨?_,hi.2 (by omega)⟩
  intro i ci
  have z : i ∈ highs (transpose M) := (mem_high _ _).mpr ci
  by_cases t : i ∈ F
  · exact (mem_out _ _ _).mp (List.mem_filter.mp t).1
  · have more := (List.nodup_cons.mpr ⟨t,nd⟩ : (i::F).Nodup).length_le_of_subset
      (l₂:=highs (transpose M)) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact z
        · exact sub m)
    rw [List.length_cons] at more
    omega

theorem nine_shared (h : Regular M 11 11) (r : Rule M)
    (two : (highs (transpose M)).length = 2) (ab : a ≠ b)
    (ha : row M allLines a = 11) (hb : row M allLines b = 11) :
    (common M a b).length = 9 := by
  have A := (rigid_high h r two ha).1
  have B := (rigid_high h r two hb).1
  have lim := upper (s:=allLines)
    (f:=fun j => bit M a j + bit M b j + if col M allLines j == 11 then 1 else 0)
    (g:=fun j => 1 + if M a j && M b j then 1 else 0) (by
      intro j _
      by_cases c : col M allLines j = 11
      · simp [A j c,B j c,bit,c]
      · cases x : M a j <;> cases y : M b j <;> simp [bit,c,x,y])
  rw [tot_add,tot_add,tot_add,tot_const,filter_count,filter_count,
      show allLines.length = 15 from List.length_finRange] at lim
  change row M allLines a + row M allLines b + (highs (transpose M)).length ≤
    15 * 1 + (common M a b).length at lim
  have cap := common_cap h ab
  omega

theorem sixty_six (h : Regular M 11 11) (two : (highs (transpose M)).length = 2)
    (ab : a ≠ b) (len : (common M a b).length = 9) :
    total (others a b) (row M (common M a b)) = 66 ∧
      ∀ i ∈ others a b, 5 ≤ row M (common M a b) i := by
  have co := project_core h ab len
  have le := upper (s:=common M a b) (f:=fun _ => 8)
    (g:=fun j => col M (others a b) j + (if col M allLines j == 9 then 1 else 0)) (by
      intro j hj
      have eq := K_fullCol M ab j hj
      have nine := h.2.1.2 j
      simp only [beq_iff_eq]
      split <;> omega)
  rw [tot_const,len,tot_add,filter_count,← mass] at le
  have nd := (List.filter_sublist (p:=fun j => col M allLines j == 9)).nodup co.nc
  have bound := nd.length_le_of_subset (l₂:=lows (transpose M)) (by
    intro j m
    exact (mem_low _ _).mpr (beq_iff_eq.mp (List.mem_filter.mp m).2))
  have nc := low_count (trans h)
  obtain ⟨s,x,_,e,other⟩ := six_fives co (by omega)
  refine ⟨s,fun y hy => ?_⟩
  by_cases same : x = y
  · rw [←same,e];decide
  · rw [other y hy same];decide

structure Frame (M : Mat) (a b : I) : Prop where
  ne : a ≠ b
  left : row M allLines a = 11
  right : row M allLines b = 11
  len : (common M a b).length = 9
  mass66 : total (others a b) (row M (common M a b)) = 66
  five : ∀ i ∈ others a b, 5 ≤ row M (common M a b) i
  miss : ∀ j, col M allLines j = 11 → M a j = false ∧ M b j = false
  useLow : ∀ j, col M allLines j = 9 → j ∈ common M a b

theorem frame (h : Regular M 11 11) (r : Rule M) (row2 : (highs M).length = 2)
    (col2 : (highs (transpose M)).length = 2) : ∃ a b, Frame M a b := by
  obtain ⟨a,b,ab,ha,hb⟩ := two_lines M row2
  have len := nine_shared h r col2 ab ha hb
  obtain ⟨s,lo⟩ := sixty_six h col2 ab len
  obtain ⟨a1,a2⟩ := rigid_high h r col2 ha
  obtain ⟨b1,b2⟩ := rigid_high h r col2 hb
  refine ⟨a,b,ab,ha,hb,len,s,lo,fun j hj => ⟨a1 j hj,b1 j hj⟩,?_⟩
  intro j hj
  exact List.mem_filter.mpr ⟨memAll j,(Bool.and_eq_true _ _).mpr ⟨a2 j hj,b2 j hj⟩⟩
end Nine
#print axioms Nine.frame
