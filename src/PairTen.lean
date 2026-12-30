module
public import PairTenLoads
@[expose] public section

/-!
The common support of two distinct lines in a degree 12–13 counterexample
has size at most nine.  Proof via the five exterior columns, no search.
-/
namespace PairTen
open Z15 Deletion

theorem twoHits {R : List I} {f : I → Nat} (nd : R.Nodup)
    (mx : ∀ i, f i ≤ 1) (lo : 2 ≤ total R f) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ f x = 1 ∧ f y = 1 := by
  have one (S : List I) (h : 1 ≤ total S f) : ∃ x ∈ S, f x = 1 := by
    apply Classical.byContradiction
    intro no
    have q := upper (s:=S) (f:=f) (g:=fun _ => 0) (by
      intro i m
      have ne : f i ≠ 1 := fun e => no ⟨i,m,e⟩
      have := mx i
      omega)
    rw [tot_const,Nat.mul_zero] at q
    omega
  obtain ⟨x,mx',ex⟩ := one R (by omega)
  rw [peel mx',ex] at lo
  obtain ⟨y,my',ey⟩ := one (R.erase x) (by omega)
  obtain ⟨yx,my⟩ := nd.mem_erase_iff.mp my'
  exact ⟨x,mx',y,my,yx.symm,ex,ey⟩

theorem fullCell {M : Mat} {T : List I} {i j : I} (mj : j ∈ T)
    (eq : row M T i = T.length) : M i j = true := by
  have b : row M (T.erase j) i ≤ (T.erase j).length := by
    rw [count_bit]; exact List.length_filter_le _ _
  have r : row M T i = bit M i j + row M (T.erase j) i := peel mj _
  rw [List.length_erase_of_mem mj] at b
  have pos := List.length_pos_of_mem mj
  cases e : M i j
  · simp [bit,e] at r
    omega
  · rfl

variable {M : Mat} {R C E : List I} {a b : I}
namespace Setup
variable (d : Setup M a b R C E)
include d

theorem obtainXY {T : List I} (len : T.length = 3) (sub : ∀ j ∈ T, j ∈ E)
    (small : total T (v M R C E) ≤ 2) (none : total R (hit M E) = 0) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ row M C x = 6 ∧ row M T x = 3 ∧ row M T y = 3 := by
  let f := fun i => six M C i * hit M T i
  let F := fun i j => six M C i * q M E i j
  have localBound (i : I) (m : i ∈ R) :
      row M E i + six M C i ≤ 4 + f i + total T (F i) := by
    have mx := d.noFive none i m
    by_cases c6 : row M C i = 6
    · have e : six M C i = 1 := by simp [six,c6]
      rw [e]
      by_cases e4 : row M E i = 4
      · by_cases full : row M T i = T.length
        · have fi : f i = 1 := by simp [f,e,hit,full]
          omega
        · have missing : ∃ j ∈ T, M i j = false := by
            apply Classical.byContradiction
            intro no
            apply full
            rw [count_bit,List.filter_eq_self.mpr (show ∀ j ∈ T, M i j = true from by
              intro j mj
              cases p : M i j
              · exact False.elim (no ⟨j,mj,p⟩)
              · rfl)]
          obtain ⟨j,mj,p⟩ := missing
          have fj : F i j = 1 := by
            unfold F
            rw [d.qval i j (sub j mj)]
            simp [e,e4,bit,p]
          rw [peel mj,fj]
          omega
      · omega
    · rw [show six M C i = 0 by simp [six,c6]]
      omega
  have s := upper (s:=R) (f:=fun i => row M E i + six M C i)
    (g:=fun i => 4 + f i + total T (F i)) localBound
  rw [tot_add,tot_add,tot_add,tot_const,d.lr,d.sixes,exchange R T F] at s
  change total R (row M E) + 5 ≤ 13*4 + total R f + total T (v M R C E) at s
  have sum := d.sum
  have eq := d.extEq
  have mx : ∀ i, f i ≤ 1 := by
    intro i
    unfold f six hit
    split <;> split <;> decide
  obtain ⟨x,hx,y,hy,xy,fx,fy⟩ := twoHits d.nr mx (by omega)
  have readF (i : I) (hi : f i = 1) : row M C i = 6 ∧ row M T i = 3 := by
    unfold f six hit at hi
    rw [len] at hi
    split at hi <;> split at hi <;> simp_all only [Nat.zero_mul,Nat.mul_zero,
      Nat.zero_ne_one, and_self]
  exact ⟨x,hx,y,hy,xy,(readF x fx).1,(readF x fx).2,(readF y fy).2⟩

theorem clash {T : List I} (nt : T.Nodup) (len : T.length = 3) (sub : ∀ j ∈ T, j ∈ E)
    (at3 : row M T a = 3)
    (x : I) (hx : x ∈ R) (y : I) (hy : y ∈ R) (xy : x ≠ y)
    (x6 : row M C x = 6) (xt : row M T x = 3) (yt : row M T y = 3) : False := by
  rw [d.r] at hx hy
  obtain ⟨xa,xb⟩ := memOthers.mp hx
  obtain ⟨ya,_⟩ := memOthers.mp hy
  have er : y ∈ (others a b).erase x := (nodupOthers a b).mem_erase_iff.mpr ⟨xy.symm,hy⟩
  rw [d.c,count_bit] at x6
  have core := (triple_equality M d.reg.1.1 d.reg.2.1.2 a b x d.ab xa xb x6).1 y er
  let f := fun j => if M y j && (M a j && M x j) then 1 else 0
  have inC : total C f = 3 := by
    rw [tripleCols,filter_row] at core
    rw [d.c,← core]
    apply congr_total
    intro j hj
    have aj := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hj).2).1
    cases p : M x j <;> cases q' : M y j <;> simp [f,bit,p,q',aj]
  have outF : 3 ≤ total E f := by
    let p := fun j => M y j && (M a j && M x j)
    have e : total E f = (E.filter p).length := filter_count E p
    rw [e,← len]
    apply nt.length_le_of_subset
    intro j m
    have aj := fullCell m (at3.trans len.symm)
    have xj := fullCell m (xt.trans len.symm)
    have yj := fullCell m (yt.trans len.symm)
    exact List.mem_filter.mpr ⟨sub j m,by simp [p,aj,xj,yj]⟩
  have amount : (tripleCols M a x y).length = 6 := by
    have cap := triple_at_most_six M d.reg.1.1 d.reg.2.1.2 a x y xa.symm ya xy.symm
    have e : (tripleCols M a x y).length = total allLines f := by
      rw [tripleCols,common,List.filter_filter,← filter_count]
    have p : total C f + total E f = total allLines f := by
      rw [d.c,d.e]
      exact Nine.partition allLines (fun j => M a j && M b j) f
    omega
  have sat := (triple_equality M d.reg.1.1 d.reg.2.1.2 a x y xa.symm ya xy.symm amount).2
  have mx := upper (s:=E) (f:=fun j => col M allLines j + 4 * f j) (g:=fun _ => 13) (by
    intro j _
    by_cases test : (M y j && (M a j && M x j)) = true
    · have m : j ∈ tripleCols M a x y := by
        rw [tripleCols,common,List.filter_filter]
        exact List.mem_filter.mpr ⟨memAll j,test⟩
      unfold f
      rw [ite_eq_left test,sat j m]; decide
    · unfold f
      rw [ite_eq_right test,Nat.mul_zero,Nat.add_zero]
      exact d.reg.2.2.2.2 j)
  rw [tot_add,tot_mul,tot_const,d.le,d.out] at mx
  omega

theorem noThree (a3 : row M E a = 3) : False := by
  obtain ⟨none,T,nt,len,sub,at3,small⟩ := d.select a3
  obtain ⟨x,hx,y,hy,xy,x6,xt,yt⟩ := d.obtainXY len sub small none
  exact d.clash nt len sub at3 x hx y hy xy x6 xt yt
end Setup

/-- Sharpens the generic bound ten for the pending branch, in either orientation. -/
theorem common_cap (h : Regular M 12 13) (ab : a ≠ b) :
    (common M a b).length ≤ 9 := by
  apply Nat.le_of_not_gt
  intro contra
  have lc := Nat.le_antisymm (pair_at_most_ten M h.1.1 h.2.1.2 a b ab) contra
  have d := prep h ab lc
  have s := d.extEq
  have ra := d.ra
  have rb := d.rb
  have p := d.part a
  have q := d.part b
  have a13 := h.2.2.2.1 a
  have b13 := h.2.2.2.1 b
  by_cases e : row M (outer M a b) a = 3
  · exact d.noThree e
  have b3 : row M (outer M a b) b = 3 := by omega
  have sw : (common M b a).length = 10 := by simpa only [common,Bool.and_comm] using lc
  apply (prep h ab.symm sw).noThree
  simpa only [outer,Bool.and_comm] using b3
end PairTen
#print axioms PairTen.common_cap
