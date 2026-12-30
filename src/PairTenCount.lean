module
public import PairTenData
@[expose] public section

namespace PairTen
open Z15 Deletion

def hit (M : Mat) (J : List I) (i : I) := if row M J i = J.length then 1 else 0

variable {M : Mat} {R C E J : List I} {a b : I}

theorem three (h : Regular M 12 13) (nd : J.Nodup) (lj : J.length = 3) :
    total allLines (hit M J) ≤ 6 ∧
    (6 ≤ total allLines (hit M J) → ∀ i, row M J i = 3 → row M allLines i = 9) := by
  match J,lj with
  | [x,y,z],_ =>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    have xy := nd.1.1
    have zx := Ne.symm nd.1.2
    have zy := Ne.symm nd.2.1
    have e : total allLines (hit M [x,y,z]) = (tripleCols (transpose M) x y z).length := by
      rw [tripleCols,common,List.filter_filter,← filter_count]
      apply congr_total
      intro i _
      cases p : M i x <;> cases q : M i y <;> cases r : M i z <;>
        simp [hit,row,bit,transpose,p,q,r]
    rw [e]
    have u := triple_at_most_six (transpose M) (safe_transpose M h.1.1)
      h.2.1.1 x y z xy zx zy
    refine ⟨u,?_⟩
    intro v i hi
    apply (triple_equality (transpose M) (safe_transpose M h.1.1)
      h.2.1.1 x y z xy zx zy (Nat.le_antisymm u v)).2 i
    cases p : M i x <;> cases q : M i y <;> cases r : M i z <;>
      simp [tripleCols,common,memAll,row,bit,transpose,p,q,r] at hi ⊢
  | [],e | [_],e | [_,_],e | _::_::_::_::_,e => simp at e

theorem four (h : Regular M 12 13) (nd : J.Nodup) (lj : J.length = 4) :
    total allLines (hit M J) ≤ 3 := by
  match J,lj with
  | [x,y,z,w],_ =>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    have n := (noFour_iff _).mp (safe_transpose M h.1.1) x y z w
      nd.1.1 (Ne.symm nd.1.2.1) (Ne.symm nd.2.1.1) (Ne.symm nd.1.2.2) (Ne.symm nd.2.1.2) nd.2.2.1
    rw [tripleCols,common,List.filter_filter,List.filter_filter,← filter_count] at n
    apply Nat.le_trans _ n
    apply upper
    intro i _
    cases p : M i x <;> cases q : M i y <;> cases r : M i z <;> cases t : M i w <;>
      simp [hit,row,bit,transpose,p,q,r,t]
  | [],e | [_],e | [_,_],e | [_,_,_],e | _::_::_::_::_::_,e => simp at e

def q (M : Mat) (E : List I) (i j : I) := hit M (E.erase j) i
def u (M : Mat) (R E : List I) (j : I) := total R fun i => q M E i j
def v (M : Mat) (R C E : List I) (j : I) := total R fun i => six M C i * q M E i j

namespace Setup
variable (d : Setup M a b R C E)
include d

theorem split (f : I → Nat) :
    total allLines f = f a + f b + total R f := by
  rw [d.r,others,peel (memAll a),peel ((List.mem_erase_of_ne d.ab.symm).mpr (memAll b)),Nat.add_assoc]

theorem cap (j : I) (m : j ∈ E) : u M R E j ≤ 3 := by
  have h := four d.reg (d.ne.erase j) (by rw [List.length_erase_of_mem m,d.le])
  rw [d.split] at h
  change total R (hit M (E.erase j)) ≤ 3
  omega

theorem range (i : I) (m : i ∈ R) : 3 ≤ row M E i ∧ row M E i ≤ 5 := by
  have h := d.lim i m
  have p := d.part i
  have lo := d.reg.2.1.1 i
  have hi : row M E i ≤ E.length := by rw [count_bit]; exact List.length_filter_le _ _
  rw [d.le] at hi
  exact ⟨by omega,hi⟩

theorem qval (i j : I) (m : j ∈ E) :
    q M E i j = if row M E i = 4 + bit M i j then 1 else 0 := by
  unfold q hit row
  rw [peel m,List.length_erase_of_mem m,d.le]
  split <;> split <;> omega

theorem incidence (i : I) (m : i ∈ R) :
    row M E i + 3 * hit M E i ≤ 3 + total E (q M E i) := by
  obtain ⟨lo,hi⟩ := d.range i m
  unfold hit
  rw [d.le]
  by_cases b5 : row M E i = 5
  · have l := upper (s:=E) (f:=bit M i) (g:=q M E i) (by
      intro j hj
      rw [d.qval i j hj,b5]
      cases e : M i j <;> simp [bit,e])
    change row M E i ≤ _ at l
    split <;> omega
  by_cases b4 : row M E i = 4
  · have l := upper (s:=E) (f:=fun _ => 1) (g:=fun j => bit M i j + q M E i j) (by
      intro j hj
      rw [d.qval i j hj,b4]
      cases e : M i j <;> simp [bit,e])
    rw [tot_const,d.le,tot_add] at l
    change 5 * 1 ≤ row M E i + _ at l
    split <;> omega
  split <;> omega

theorem totalU :
    total R (row M E) + 3 * total R (hit M E) ≤ 39 + total E (u M R E) := by
  have x := upper (s:=R) (f:=fun i => row M E i + 3 * hit M E i)
    (g:=fun i => 3 + total E (q M E i)) d.incidence
  rw [tot_add,tot_mul,tot_add,tot_const,d.lr,exchange R E (q M E)] at x
  exact x

theorem pair (j k : I) (mj : j ∈ E) (mk : k ∈ E) (jk : j ≠ k) :
    let T := (E.erase j).erase k
    u M R E j + u M R E k ≤ total R (hit M T) + total R (hit M E) := by
  intro T
  have mk' : k ∈ E.erase j := d.ne.mem_erase_iff.mpr ⟨jk.symm,mk⟩
  have len : T.length = 3 := by
    unfold T
    rw [List.length_erase_of_mem mk',List.length_erase_of_mem mj,d.le]
  unfold u
  rw [← tot_add,← tot_add]
  apply upper
  intro i mi
  rw [d.qval i j mj,d.qval i k mk]
  unfold hit
  rw [len,d.le]
  have f : row M E i = bit M i j + (bit M i k + row M T i) := by
    unfold row
    rw [peel mj,peel mk']
  have bj : bit M i j ≤ 1 := by unfold bit; split <;> decide
  have bk : bit M i k ≤ 1 := by unfold bit; split <;> decide
  have mx : row M T i ≤ 3 := by rw [count_bit,← len];exact List.length_filter_le _ _
  split <;> split <;> split <;> split <;> omega
end Setup
end PairTen
#print axioms PairTen.Setup.totalU
#print axioms PairTen.Setup.pair
