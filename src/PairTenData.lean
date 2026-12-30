module
public import NineBase
public import NineCore
@[expose] public section


/-! Local consequences of a pair of rows sharing ten columns. -/
namespace PairTen
open Z15 Deletion

def six (M : Mat) (C : List I) (i : I) := if row M C i = 6 then 1 else 0

theorem quad7 (d : Nat) : 7*d ≤ d*d + 12 := by
  by_cases h : 4 ≤ d
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases e with rfl | rfl | rfl | rfl <;> decide

theorem atMostFive {M : Mat} {R C : List I} (nd : R.Nodup) (lc : C.length = 10)
    (pb : PairBound M R C) : total R (six M C) ≤ 5 := by
  let p := fun i => row M C i == 6
  have eq : total R (six M C) = (R.filter p).length := by
    rw [← filter_count]
    simp [p,beq_iff_eq]
    rfl
  rw [eq]
  apply Nat.le_of_not_gt
  intro h
  let T := (R.filter p).take 6
  have l : T.length = 6 := List.length_take_of_le h
  have n : T.Nodup := (List.take_sublist 6 _).nodup (List.filter_sublist.nodup nd)
  have tr (i : I) (hi : i ∈ T) : i ∈ R ∧ row M C i = 6 := by
    obtain ⟨m,e⟩ := List.mem_filter.mp (List.mem_of_mem_take hi)
    exact ⟨m,beq_iff_eq.mp e⟩
  have pt : PairBound M T C := fun i hi j hj => pb i (tr i hi).1 j (tr j hj).1
  have sq := square_bound n pt
  have cnt : total C (col M T) = 36 := by
    rw [← mass, congr_total (g := fun _ => 6) (fun i hi => (tr i hi).2), tot_const, l]
  rw [l,cnt] at sq
  have bound := upper (s := C) (f := fun j => 7 * col M T j)
    (g := fun j => col M T j * col M T j + 12) (fun j _ => quad7 _)
  rw [tot_add,tot_mul,tot_const,lc,cnt] at bound
  omega

theorem shape {M : Mat} {a b : I} (h : Regular M 12 13) (ab : a ≠ b)
    (lc : (common M a b).length = 10) :
    total (common M a b) (col M allLines) = 90 ∧
    total (others a b) (six M (common M a b)) = 5 ∧
    (∀ i ∈ others a b, row M (common M a b) i ≤ 6) := by
  let R := others a b
  let C := common M a b
  have lr : R.length = 13 := lengthOthers ab
  change C.length = 10 at lc
  have low := upper (s:=C) (f:=fun _ => 9) (g:=col M allLines) (fun j _ => h.2.1.2 j)
  rw [tot_const,lc] at low
  have massC := congr_total (L:=C) (f:=col M allLines)
    (g:=fun j => 2 + col M R j) (Nine.K_fullCol M ab)
  rw [tot_add,tot_const,lc,← mass M R C] at massC
  have lim (i : I) (hi : i ∈ R) : row M C i ≤ 6 := by
    obtain ⟨ia,ib⟩ := memOthers.mp hi
    rw [count_bit]
    exact triple_at_most_six M h.1.1 h.2.1.2 a b i ab ia ib
  have hi := upper (s:=R) (f:=row M C) (g:=fun i => 5 + six M C i)
    (fun i m => by have := lim i m; unfold six; split <;> omega)
  rw [tot_add,tot_const,lr] at hi
  have bound : total R (six M C) ≤ 5 :=
    atMostFive (nodupOthers a b) lc (pair_residual h.1.1 ab)
  change total C (col M allLines) = 90 ∧ total R (six M C) = 5 ∧ _
  exact ⟨by omega, by omega, lim⟩

def outer (M : Mat) (a b : I) := allLines.filter fun j => !(M a j && M b j)
structure Setup (M : Mat) (a b : I) (R C E : List I) : Prop where
  reg : Regular M 12 13
  ab : a ≠ b
  r : R = others a b
  c : C = common M a b
  e : E = outer M a b
  nr : R.Nodup
  ne : E.Nodup
  lr : R.length = 13
  le : E.length = 5
  lc : C.length = 10
  out : total E (col M allLines) = 56
  sum : row M E a + row M E b + total R (row M E) = 56
  sixes : total R (six M C) = 5
  lim : ∀ i ∈ R, row M C i ≤ 6
  part : ∀ i, row M C i + row M E i = row M allLines i
  ra : row M C a = 10
  rb : row M C b = 10
  ext : row M E a + row M E b ≤ 5

theorem prep {M : Mat} {a b : I} (h : Regular M 12 13) (ab : a ≠ b)
    (lc : (common M a b).length = 10) :
    Setup M a b (others a b) (common M a b) (outer M a b) := by
  let p := fun j => M a j && M b j
  let C := common M a b
  let E := outer M a b
  have le : E.length = 5 := by
    have q := Nine.partition allLines p (fun _ => 1)
    rw [tot_const,tot_const,tot_const,show allLines.length=15 from List.length_finRange] at q
    change (common M a b).length * 1 + E.length * 1 = 15 * 1 at q
    omega
  obtain ⟨tot,ns,lim⟩ := shape h ab lc
  have out : total E (col M allLines) = 56 := by
    have q := Nine.partition allLines p (col M allLines)
    rw [← mass M allLines allLines] at q
    change total (common M a b) (col M allLines) + total E (col M allLines) = weight M at q
    rw [h.1.2,tot] at q
    omega
  refine ⟨h,ab,rfl,rfl,rfl,nodupOthers _ _,List.filter_sublist.nodup nodupAll,
    lengthOthers ab,le,lc,out,?_,ns,lim,fun i => Nine.partition allLines p (bit M i),?_,?_,?_⟩
  · have mb := (List.mem_erase_of_ne ab.symm).mpr (memAll b)
    rw [← mass,peel (memAll a),peel mb,← Nat.add_assoc] at out
    exact out
  · rw [count_bit,List.filter_eq_self.mpr (fun j (hj : j ∈ common M a b) =>
        ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hj).2).1),lc]
  · rw [count_bit,List.filter_eq_self.mpr (fun j (hj : j ∈ common M a b) =>
        ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hj).2).2),lc]
  · have s := upper (s:=E) (f:=fun j => bit M a j + bit M b j) (g:=fun _ => 1) (by
      intro j hj
      have m := (List.mem_filter.mp hj).2
      cases u : M a j <;> cases v : M b j <;> simp [bit,u,v] at m ⊢)
    rw [tot_add,tot_const,le] at s
    exact s
end PairTen
#print axioms PairTen.prep
