module
public import Pivot
@[expose] public section


/-! Initial numerical and intersection constraints for the degree-eight branch.
All cardinalities are list lengths or sums over distinct original indices.
The sorted search and exhaustion of its extensions are separate obligations. -/
namespace Deletion
open Z15

def inside (M : Mat) (a : I) := allLines.filter (M a)
def outside (M : Mat) (a : I) := allLines.filter (fun j => !(M a j))
def misses (M : Mat) (a b : I) := (inside M a).filter (fun j => !(M b j))
def missedByAny (M : Mat) (a b x y : I) :=
  (inside M a).filter (fun j => !(M b j && M x j && M y j))

theorem partition_sum (L : List I) (p : I → Bool) (f : I → Nat) :
    total (L.filter p) f + total (L.filter (fun x => !(p x))) f = total L f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases e : p a <;> simp only [List.filter,e,Bool.not_true,Bool.not_false,
      tot_cons] <;> omega

theorem partition_len (L : List I) (p : I → Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  have h := partition_sum L p (fun _ => 1)
  simp only [tot_const,Nat.mul_one] at h
  exact h

theorem inside_size (M : Mat) (a : I) (ha : row M allLines a = 8) :
    (inside M a).length = 8 := (count_bit M allLines a).symm.trans ha

theorem miss_min (M : Mat) (safe : NoFour M) (hw : weight M = 146)
    (hd : DeletedBound129 M) (a : I) (ha : row M allLines a = 8)
    (b : I) (ab : a ≠ b) : 2 ≤ (misses M a b).length := by
  have e := partition_len (inside M a) (M b)
  have f : (inside M a).filter (M b) = common M a b := by
    simp only [inside,common,List.filter_filter,Bool.and_comm]
  rw [f,inside_size M a ha] at e
  have := pivot_common_le_six M safe hw hd a ha b ab
  unfold misses
  omega

theorem miss_three (M : Mat) (safe : NoFour M)
    (a : I) (ha : row M allLines a = 8) (b x y : I) (ab : a ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (xy : x ≠ y) :
    5 ≤ (missedByAny M a b x y).length := by
  have e := partition_len (inside M a) (fun j => M b j && M x j && M y j)
  have f : (inside M a).filter (fun j => M b j && M x j && M y j) =
      (tripleCols M a b x).filter (M y) := by
    simp only [inside,tripleCols,common,List.filter_filter,Bool.and_left_comm,Bool.and_comm]
  rw [f,inside_size M a ha] at e
  have := (noFour_iff M).mp safe a b x y ab xa xb ya yb xy
  unfold missedByAny
  omega

def deficit (M : Mat) (a : I) (j : I) :=
  ((allLines.erase a).filter (fun x => !(M x j))).length

theorem mask_budget (M : Mat) (hw : weight M = 146) (hd : DeletedBound129 M)
    (a : I) (ha : row M allLines a = 8) :
    (inside M a).length = 8 ∧ (outside M a).length = 7 ∧
    (∀ j ∈ inside M a, deficit M a j ≤ 5) ∧
    total (inside M a) (deficit M a) ≤ 40 ∧
    (∀ j ∈ outside M a, 9 ≤ col M (allLines.erase a) j) ∧
    total (outside M a) (col M (allLines.erase a)) + (40 - total (inside M a) (deficit M a)) = 66 := by
  have inc := inside_size M a ha
  have out : (outside M a).length = 7 := by
    have e := partition_len allLines (M a)
    change (inside M a).length + (outside M a).length = allLines.length at e
    rw [inc,show allLines.length = 15 from List.length_finRange] at e
    omega
  have e : ∀ j, col M (allLines.erase a) j + deficit M a j = 14 := by
    intro j
    have d := partition_len (allLines.erase a) (fun i => M i j)
    rw [← filter_count, lenErase] at d
    exact d
  have small : ∀ j ∈ inside M a, deficit M a j ≤ 5 := by
    intro j hj
    have h := (eight_pivot M hw hd a ha).2 j (List.mem_filter.mp hj).2
    have q := lost (M := M) (memAll a) j
    have := e j
    omega
  have bound := upper (g := fun _ => 5) small
  rw [tot_const,inc] at bound
  refine ⟨inc,out,small,bound,?_,?_⟩
  · intro j hj
    have lo := (eight_pivot M hw hd a ha).1 j
    have t : M a j = false := by simpa using (List.mem_filter.mp hj).2
    have u : col M allLines j = bit M a j + col M (allLines.erase a) j := peel (memAll a) _
    simp only [bit,t,Bool.false_eq_true,ite_false,Nat.zero_add] at u
    exact u ▸ lo
  · have mass14 : total allLines (col M (allLines.erase a)) = 138 := by
      rw [← mass]
      unfold weight at hw
      rw [peel (memAll a),ha] at hw
      omega
    have mid := partition_sum allLines (M a) (col M (allLines.erase a))
    change total (inside M a) _ + total (outside M a) _ = _ at mid
    rw [mass14] at mid
    have eq := congr_total (L := inside M a) (f := fun j =>
      col M (allLines.erase a) j + deficit M a j) (g := fun _ => 14) (fun j _ => e j)
    rw [tot_add,tot_const,inc] at eq
    omega

end Deletion
