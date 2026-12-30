module
public import NineFew
@[expose] public section


/-!
The two high lines on each side are forced by the omitted-column rule.
This lemma is conditional on that rule in both orientations.
-/
namespace Nine
open Z15 Deletion

variable {M : Mat}

/-- A high row must omit at least two high columns. -/
theorem opposite (h : Regular M 11 11) (rule : Rule M)
    (i : I) (hi : row M allLines i = 11) : 2 ≤ (highs (transpose M)).length := by
  have le := (aug_high h.2.2.2.2 rule i hi (out_four M i hi)).1
  rw [aug_sum,hi,filter_count] at le
  have nd : ((outside M i).filter fun j => col M allLines j == 11).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup nodupAll)
  have sub : (outside M i).filter (fun j => col M allLines j == 11) ⊆ highs (transpose M) :=
    fun j hj => (mem_high _ j).mpr (beq_iff_eq.mp (List.mem_filter.mp hj).2)
  have k := nd.length_le_of_subset sub
  unfold outside at k
  omega

/-- At least one high row or column exists by regularity, so the bound
on the opposite side can be applied twice. -/
theorem at_least_two (h : Regular M 11 11) (r : Rule M) (s : Rule (transpose M)) :
    2 ≤ (highs M).length ∧ 2 ≤ (highs (transpose M)).length := by
  have some_high : (∃ i, row M allLines i = 11) ∨ (∃ j, col M allLines j = 11) := by
    apply Classical.byContradiction
    intro no
    apply h.2.2.1
    constructor
    · intro i
      have ne : row M allLines i ≠ 11 := fun e => no (.inl ⟨i,e⟩)
      have := h.2.2.2.1 i
      omega
    · intro j
      have ne : col M allLines j ≠ 11 := fun e => no (.inr ⟨j,e⟩)
      have := h.2.2.2.2 j
      omega
  have once {N : Mat} (reg : Regular N 11 11) (rule : Rule N)
      (size : 2 ≤ (highs N).length) : 2 ≤ (highs (transpose N)).length := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < (highs N).length by omega)
    exact opposite reg rule i ((mem_high _ _).mp hi)
  rcases some_high with ⟨i,hi⟩ | ⟨j,hj⟩
  · have t := opposite h r i hi
    exact ⟨once (trans h) s t,t⟩
  · have t := opposite (trans h) s j hj
    exact ⟨t,once h r t⟩

/-- A row of degree eleven misses at most one column of degree nine. -/
theorem low_missing (h : Regular M 11 11) (r : Rule M)
    (i : I) (hi : row M allLines i = 11) :
    total allLines (fun j => if !(M i j) && (col M allLines j == 9) then 1 else 0) ≤ 1 := by
  have bound := upper (s := outside M i)
    (f := fun j => col M allLines j + 2 * (if col M allLines j == 9 then 1 else 0))
    (g := fun _ => 11)
    (fun j _ => by
      have := h.2.2.2.2 j
      simp only [beq_iff_eq]
      split <;> omega)
  rw [tot_add,tot_mul,filter_count,tot_const,out_four M i hi] at bound
  have sum := r i hi
  rw [filter_count]
  unfold outside at bound sum
  rw [List.filter_filter] at bound
  simp only [Bool.and_comm (!(M i _))]
  omega

/-- Four high rows would cover all but four of the low columns. -/
theorem not_both_four (h : Regular M 11 11) (r : Rule M)
    (a : 4 ≤ (highs M).length) (b : 4 ≤ (highs (transpose M)).length) : False := by
  let T := (highs M).take 4
  have nd : T.Nodup := (List.take_sublist 4 _).nodup (List.filter_sublist.nodup nodupAll)
  have sub : ∀ i ∈ T, row M allLines i = 11 :=
    fun i hi => (mem_high _ _).mp (List.mem_of_mem_take hi)
  obtain ⟨w,x,y,z,e⟩ := fourItems (show T.length = 4 from List.length_take_of_le a)
  rw [e] at nd sub
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  let low := fun j => col M allLines j == 9
  let miss := fun i j => if !(M i j) && low j then 1 else 0
  let all := fun j => (M z j && M y j) && (M w j && M x j)
  have maxCommon := (noFour_iff M).mp h.1.1 w x y z nd.1.1 (Ne.symm nd.1.2.1)
    (Ne.symm nd.2.1.1) (Ne.symm nd.1.2.2) (Ne.symm nd.2.1.2) nd.2.2.1
  rw [tripleCols,common,List.filter_filter,List.filter_filter] at maxCommon
  change (allLines.filter all).length ≤ 3 at maxCommon
  have bound := upper (s := allLines) (f := fun j => if low j then 1 else 0)
    (g := fun j => miss w j + miss x j + miss y j + miss z j + if all j then 1 else 0)
    (fun j _ => by
      unfold all miss
      cases low j <;> cases M w j <;> cases M x j <;> cases M y j <;> cases M z j <;> decide)
  rw [tot_add,tot_add,tot_add,tot_add,filter_count allLines low,filter_count allLines all] at bound
  have limit (i) (hi : row M allLines i = 11) : total allLines (miss i) ≤ 1 := low_missing h r i hi
  have w1 := limit w (sub w (by simp))
  have x1 := limit x (sub x (by simp))
  have y1 := limit y (sub y (by simp))
  have z1 := limit z (sub z (by simp))
  have len : (allLines.filter low).length = 4 + (highs (transpose M)).length := low_count (trans h)
  omega

theorem two_each {M : Mat} (h : Regular M 11 11) (r : Rule M) (s : Rule (transpose M)) :
    (highs M).length = 2 ∧ (highs (transpose M)).length = 2 := by
  obtain ⟨a,b⟩ := at_least_two h r s
  by_cases big : 4 ≤ (highs M).length
  · have b3 : (highs (transpose M)).length ≤ 3 :=
      Nat.le_of_not_gt (not_both_four h r big)
    have := few h r b3
    omega
  · have b2 : (highs (transpose M)).length ≤ 2 := few (trans h) s (Nat.le_of_not_gt big)
    have a2 := few h r (by omega)
    omega

end Nine
#print axioms Nine.two_each
