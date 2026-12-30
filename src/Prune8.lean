module
public import Order8
public import Remask8
@[expose] public section


/-!
Replay one explicit improvement. V contains the original masks in the
new row order. Q lists the old column indices in the new column order.
Compare the masks themselves first. Only the first position at which
they differ needs a comparison of deficit counts.
-/
namespace EightB

def improve8 (Q : List Nat) : List Nat → List Nat → Bool
  | x::X, y::Y =>
    let z := remask Q y
    if z = x then improve8 Q X Y else decide (x < z ∧ pc y ≤ pc x)
  | _, _ => false

def shrink8 (W V Q : List Nat) : Bool :=
  decide (V.Perm W) && decide (Q.Perm (List.range 10)) && improve8 Q W V

theorem improve8_sound {Q W V : List Nat} (hq : Q.Perm (List.range 10))
    (bw : ∀ m ∈ W, m < 1024) (bv : ∀ m ∈ V, m < 1024)
    (e : improve8 Q W V = true) : smaller (V.map (remask Q)) W = true := by
  induction W generalizing V with
  | nil => simp [improve8] at e
  | cons x X ih =>
    cases V with
    | nil => simp [improve8] at e
    | cons y Y =>
      by_cases hit : remask Q y = x
      · simp only [improve8,hit,↓reduceIte] at e
        rw [List.map_cons,smaller,hit,ite_eq_left rfl]
        exact ih (fun m hm => bw m (List.mem_cons_of_mem _ hm))
                 (fun m hm => bv m (List.mem_cons_of_mem _ hm)) e
      · simp only [improve8,hit,↓reduceIte,decide_eq_true_eq] at e
        have eq := pc_remask Q y hq (bv y List.mem_cons_self)
        have bz : remask Q y < 1024 := by
          have h := Digits.bound (Q.map y.testBit)
          rw [List.length_map,hq.length_eq,List.length_range] at h
          exact h
        have lt : rowKey (remask Q y) < rowKey x := by unfold rowKey; omega
        rw [List.map_cons,smaller,ite_eq_right (Nat.ne_of_lt lt),decide_eq_true_eq]
        exact lt

theorem shrink8_no {W V Q : List Nat} (o : Optimal W)
    (bd : ∀ m ∈ W, m < 1024) (e : shrink8 W V Q = true) : False := by
  simp only [shrink8,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨pv,pq⟩,hit⟩ := e
  have imp := improve8_sound pq bd (fun m hm => bd m (pv.mem_iff.mp hm)) hit
  exact Bool.noConfusion ((o V Q pv pq).symm.trans imp)

end EightB
#print axioms EightB.shrink8_no
