module
public import MatrixPath
@[expose] public section


/-! Rule out two initial rows with union of weight at most two.
The twelve remaining rows must each contribute at least three missing
positions outside that union. In the weight-two case the six remaining
columns can hold at most thirty such positions. -/
namespace Phase72
open Z15Review71 DM

theorem countCol_sum (L : List Nat) (k : Nat) :
    countCol L k = sm L (fun m => bit m k) := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    rw [sm_cons,← ih]
    cases e : m.testBit k <;> simp [countCol,bit,e,Nat.add_comm]

theorem first_pair_min (a b : Nat) (T : List Nat) (hl : (a :: b :: T).length = 14)
    (tr : Triple (a :: b :: T)) (cap : ∀ k, k < 8 → countCol (a :: b :: T) k ≤ 5) :
    3 ≤ pc 8 (a ||| b) := by
  have len : T.length = 12 := by simp only [List.length_cons] at hl; omega
  let f := fun m j => bit (a ||| b ||| m) j
  have lo := sm_mono (L := T) (f := fun _ => 5) (g := fun m => sm (List.range 8) (f m))
    (fun m hm => by
      rw [show sm (List.range 8) (f m) = pc 8 (a ||| b ||| m) from (pc_eq_sum _ _).symm]
      exact tr a b m (((List.singleton_sublist.mpr hm).cons_cons b).cons_cons a))
  rw [sm_const,len,sm_swap T (List.range 8) f] at lo
  have hi := sm_mono (L := List.range 8) (f := fun j => sm T (fun m => f m j))
    (g := fun j => 5 + 7 * bit (a ||| b) j) (fun j hj => by
      have limit := cap j (List.mem_range.mp hj)
      rw [countCol_sum,sm_cons,sm_cons] at limit
      cases h : (a ||| b).testBit j
      · have e : (fun m => f m j) = (fun m => bit m j) := by
          funext m
          simp only [f,bit,Nat.testBit_or (a ||| b) m,h,Bool.false_or]
        rw [e,show bit (a ||| b) j = 0 by simp [bit,h]]
        omega
      · have e : (fun m => f m j) = (fun _ => 1) := by
          funext m
          simp only [f,bit,Nat.testBit_or (a ||| b) m,h,Bool.true_or,ite_true]
        rw [e,sm_const,len,show bit (a ||| b) j = 1 by simp [bit,h]]
        decide)
  rw [sm_add,sm_const,List.length_range,sm_mul,← pc_eq_sum] at hi
  omega

theorem no_double_three (T : List Nat) (hl : (3 :: 3 :: T).length = 14)
    (tr : Triple (3 :: 3 :: T)) (cap : ∀ k, k < 8 → countCol (3 :: 3 :: T) k ≤ 5) :
    False :=
  (by decide : ¬ 3 ≤ pc 8 (3 ||| 3)) (first_pair_min 3 3 T hl tr cap)

open Z15 Deletion

theorem ordered_no_double_three (M : Mat) (sm : Small M) (ord : Ordered M)
    (hd : DeletedBound129 M) (T : List Nat) : Z M ≠ 3 :: 3 :: T := by
  intro h
  have len : (Z M).length = 14 := by rw [Z,List.length_map,lenErase]
  have tr := matrix_triples M ord.1 sm.1.1
  have cap := (inner_limits M sm.1.1 sm.1.2 hd ord.1).2.2.1
  rw [h] at len tr cap
  exact no_double_three T len tr cap

end Phase72
