module
public import NineBase
@[expose] public section


/-!
For three hypothetical high rows count each entry on a high column as
occupied, even if it is zero. Each augmented row then has size at least 13.
The triple bound forces equality in every row, so no low column can be
missed. Seven low columns contradict the triple bound.
-/
namespace Nine
open Z15 Deletion

def aug (M : Mat) (i j : I) : Nat :=
  if M i j then 1 else if col M allLines j == 11 then 1 else 0

theorem aug_sum (M : Mat) (i : I) (S : List I) :
    total S (aug M i) = row M S i +
      total (S.filter fun j => !(M i j)) (fun j => if col M allLines j == 11 then 1 else 0) := by
  unfold row
  induction S with
  | nil => simp
  | cons j js ih =>
    cases e : M i j <;> simp [aug, bit, e, ih, Nat.add_assoc, Nat.add_left_comm]

theorem aug_high {M : Mat} (cap : ∀ j, col M allLines j ≤ 11)
    (rule : Rule M) (i : I) (hi : row M allLines i = 11) (lo : (outside M i).length = 4) :
    13 ≤ total allLines (aug M i) ∧
    (total allLines (aug M i) = 13 → ∀ j, col M allLines j = 9 → M i j = true) := by
  let f := fun j => if col M allLines j == 11 then 1 else 0
  have bound (s : List I) : total s (col M allLines) ≤ s.length * 10 + total s f := by
    have q := upper (s := s) (f := col M allLines) (g := fun j => 10 + f j)
      (fun j _ => by
        have := cap j
        simp only [f, beq_iff_eq]
        split <;> omega)
    rw [tot_add, tot_const] at q
    exact q
  have q := rule i hi
  have n := bound (outside M i)
  have e : total allLines (aug M i) = 11 + total (outside M i) f := by
    rw [aug_sum,hi]
    rfl
  constructor
  · omega
  · intro tight j low
    cases hit : M i j
    · have m : j ∈ outside M i := List.mem_filter.mpr ⟨memAll j,by simp [hit]⟩
      have rest := bound ((outside M i).erase j)
      rw [List.length_erase_of_mem m,lo] at rest
      have zero : f j = 0 := by simp [f,low]
      rw [peel m,low] at q
      rw [peel m,zero] at e
      omega
    · rfl

theorem aug_three {M : Mat} {x y z : I} (safe : NoFour M) (hc : ColumnMin9 M)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    total allLines (aug M x) + total allLines (aug M y) + total allLines (aug M z)
      ≤ 30 + (highs (transpose M)).length + 6 := by
  let p := fun j => col M allLines j == 11
  let t := fun j => M z j && (M x j && M y j)
  have q := upper (s := allLines)
    (f := fun j => aug M x j + aug M y j + aug M z j)
    (g := fun j => 2 + (if p j then 1 else 0) + (if t j then 1 else 0))
    (fun j _ => by
      unfold aug p t
      cases M x j <;> cases M y j <;> cases M z j <;> cases (col M allLines j == 11) <;> decide)
  rw [tot_add,tot_add,tot_add,tot_add,tot_const,filter_count,filter_count,
    show allLines.length = 15 from List.length_finRange] at q
  have tt : (allLines.filter t).length ≤ 6 := by
    have s := triple_at_most_six M safe hc x y z xy zx zy
    rw [tripleCols,common,List.filter_filter] at s
    exact s
  have e : (allLines.filter p).length = (highs (transpose M)).length := rfl
  omega

theorem few {M : Mat} (h : Regular M 11 11) (rule : Rule M)
    (b : (highs (transpose M)).length ≤ 3) : (highs M).length ≤ 2 := by
  have lo := out_four M
  have lowsLen := low_count (trans h)
  apply Nat.le_of_not_gt
  intro bad
  let T := (highs M).take 3
  have nd : T.Nodup := (List.take_sublist 3 _).nodup (List.filter_sublist.nodup nodupAll)
  have sub : ∀ i ∈ T, row M allLines i = 11 :=
    fun i hi => beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).2
  have len : T.length = 3 := List.length_take_of_le bad
  have three : ∃ x y z, T = [x,y,z] := by
    match T, len with
    | [x,y,z], _ => exact ⟨x,y,z,rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
    | [_,_], h => simp at h
    | _::_::_::_::_ , h => simp at h
  obtain ⟨x,y,z,e⟩ := three
  rw [e] at nd sub
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  have X := sub x (by simp)
  have Y := sub y (by simp)
  have Z := sub z (by simp)
  obtain ⟨x13,pX⟩ := aug_high h.2.2.2.2 rule x X (lo x X)
  obtain ⟨y13,pY⟩ := aug_high h.2.2.2.2 rule y Y (lo y Y)
  obtain ⟨z13,pZ⟩ := aug_high h.2.2.2.2 rule z Z (lo z Z)
  have cap := aug_three h.1.1 h.2.1.2 nd.1.1 (Ne.symm nd.1.2) (Ne.symm nd.2.1)
  have all : lows (transpose M) ⊆ tripleCols M x y z := by
    intro j hj
    have low : col M allLines j = 9 := beq_iff_eq.mp (List.mem_filter.mp hj).2
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨memAll j,
      Bool.and_eq_true _ _ |>.mpr ⟨pX (by omega) j low,pY (by omega) j low⟩⟩,pZ (by omega) j low⟩
  have ld : (lows (transpose M)).Nodup := List.filter_sublist.nodup nodupAll
  have upper := triple_at_most_six M h.1.1 h.2.1.2 x y z nd.1.1 (Ne.symm nd.1.2) (Ne.symm nd.2.1)
  have limit := ld.length_le_of_subset all
  omega

end Nine
#print axioms Nine.few
