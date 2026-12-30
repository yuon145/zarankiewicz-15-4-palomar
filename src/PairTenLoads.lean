module
public import PairTenCount
@[expose] public section

namespace PairTen
open Z15 Deletion
namespace Setup

variable {M : Mat} {R C E : List I} {a b : I} (d : Setup M a b R C E)
include d

theorem bounds :
    12 + 3 * total R (hit M E) ≤ total E (u M R E) ∧ total E (u M R E) ≤ 15 := by
  have x := upper (s:=E) (f:=u M R E) (g:=fun _ => 3) d.cap
  rw [tot_const,d.le] at x
  have s := d.sum
  have p := d.ext
  have q := d.totalU
  exact ⟨by omega,x⟩

theorem partner (j : I) (mj : j ∈ E) :
    ∃ k ∈ E, j ≠ k ∧ u M R E k = 3 := by
  apply Classical.byContradiction
  intro no
  have x := upper (s:=E.erase j) (f:=u M R E) (g:=fun _ => 2) (by
    intro k mk
    obtain ⟨kj,m⟩ := d.ne.mem_erase_iff.mp mk
    have low : u M R E k ≠ 3 := fun e => no ⟨k,m,kj.symm,e⟩
    have high := d.cap k m
    omega)
  rw [tot_const,List.length_erase_of_mem mj,d.le] at x
  have lo := d.bounds.1
  rw [peel mj] at lo
  have b := d.cap j mj
  omega

theorem high (none : total R (hit M E) = 0) (j : I) (mj : j ∈ E) (big : u M R E j = 3) :
    v M R C E j = 0 := by
  obtain ⟨k,mk,jk,large⟩ := d.partner j mj
  let T := (E.erase j).erase k
  have mk' : k ∈ E.erase j := d.ne.mem_erase_iff.mpr ⟨jk.symm,mk⟩
  have len : T.length = 3 := by
    unfold T
    rw [List.length_erase_of_mem mk',List.length_erase_of_mem mj,d.le]
  have mass : 6 ≤ total allLines (hit M T) := by
    have q := d.pair j k mj mk jk
    change u M R E j + u M R E k ≤ total R (hit M T) + total R (hit M E) at q
    rw [d.split]
    omega
  have sat := (three d.reg ((d.ne.erase j).erase k) len).2 mass
  unfold v
  rw [congr_total (g:=fun _ => 0) ?_,tot_const,Nat.mul_zero]
  intro i _
  by_cases eq : row M C i = 6
  · by_cases hit4 : row M (E.erase j) i = (E.erase j).length
    · rw [List.length_erase_of_mem mj,d.le] at hit4
      have r : row M (E.erase j) i = bit M i k + row M T i := by
        unfold row
        rw [peel mk']
      have p : row M E i = bit M i j + row M (E.erase j) i := peel mj _
      have mx : row M T i ≤ 3 := by rw [count_bit,← len]; exact List.length_filter_le _ _
      have bk : bit M i k ≤ 1 := by unfold bit; split <;> decide
      have s := sat i (show row M T i = 3 by omega)
      have z := d.part i
      omega
    · simp [q,hit,hit4]
  · simp [six,eq]

theorem vb (none : total R (hit M E) = 0) (j : I) (mj : j ∈ E) :
    v M R C E j + 2 * u M R E j ≤ 6 := by
  by_cases e : u M R E j = 3
  · rw [d.high none j mj e,e]; decide
  have l : v M R C E j ≤ u M R E j := by
    apply upper
    intro i _
    unfold six
    split <;> simp
  have m := d.cap j mj
  omega

theorem noFive (none : total R (hit M E) = 0) (i : I) (m : i ∈ R) : row M E i ≤ 4 := by
  have mx := (d.range i m).2
  rw [peel m] at none
  have e : row M E i ≠ 5 := by
    intro hi
    have g : hit M E i = 1 := by simp [hit,d.le,hi]
    omega
  omega

theorem totalV (none : total R (hit M E) = 0) :
    total R (row M E) + 5 ≤ 52 + total E (v M R C E) := by
  let F := fun i j => six M C i * q M E i j
  have localBound (i : I) (m : i ∈ R) :
      row M E i + six M C i ≤ 4 + total E (F i) := by
    have l := d.noFive none i m
    have n := d.incidence i m
    by_cases e : row M C i = 6
    · have g : F i = q M E i := by funext j; simp [F,six,e]
      rw [g,show six M C i = 1 by simp [six,e]]
      omega
    · rw [show six M C i = 0 by simp [six,e]]
      omega
  have s := upper (s:=R) (f:=fun i => row M E i + six M C i)
    (g:=fun i => 4 + total E (F i)) localBound
  rw [tot_add,tot_add,tot_const,d.lr,d.sixes,exchange R E F] at s
  exact s

theorem extEq : row M E a + row M E b = 5 := by
  have lo := d.totalU
  have mx := d.bounds.2
  have sum := d.sum
  have ext := d.ext
  by_cases none : total R (hit M E) = 0
  · have l := d.totalV none
    have uBound := upper (s:=E) (f:=fun j => v M R C E j + 2 * u M R E j)
      (g:=fun _ => 6) (d.vb none)
    rw [tot_add,tot_mul,tot_const,d.le] at uBound
    omega
  · omega

theorem miss (a3 : row M E a = 3) :
    ∃ j ∈ E, ∃ k ∈ E, j ≠ k ∧
      row M ((E.erase j).erase k) a = 3 ∧ u M R E j + u M R E k ≤ 4 + total R (hit M E) := by
  have l (S : List I) (lt : row M S a < S.length) : ∃ j ∈ S, M a j = false := by
    apply Classical.byContradiction
    intro no
    rw [count_bit,List.filter_eq_self.mpr (show ∀ j ∈ S, M a j = true from by
      intro j mj
      cases e : M a j
      · exact False.elim (no ⟨j,mj,e⟩)
      · rfl)] at lt
    omega
  obtain ⟨j,mj,p⟩ := l E (by rw [a3,d.le];decide)
  have aj : row M (E.erase j) a = 3 := by
    unfold row at a3
    rw [peel mj,show bit M a j = 0 by simp [bit,p],Nat.zero_add] at a3
    exact a3
  obtain ⟨k,mk',r⟩ := l (E.erase j) (by rw [aj,List.length_erase_of_mem mj,d.le];decide)
  obtain ⟨kj,mk⟩ := d.ne.mem_erase_iff.mp mk'
  let T := (E.erase j).erase k
  have at3 : row M T a = 3 := by
    unfold row at aj
    rw [peel mk',show bit M a k = 0 by simp [bit,r],Nat.zero_add] at aj
    exact aj
  refine ⟨j,mj,k,mk,kj.symm,at3,?_⟩
  have len : T.length = 3 := by
    unfold T
    rw [List.length_erase_of_mem mk',List.length_erase_of_mem mj,d.le]
  have low := d.pair j k mj mk kj.symm
  change u M R E j + u M R E k ≤ total R (hit M T) + total R (hit M E) at low
  have s := three d.reg ((d.ne.erase j).erase k) len
  have ra := d.ra
  have part := d.part a
  have b : total allLines (hit M T) < 6 :=
    Nat.lt_of_not_ge (fun h => by have := s.2 h a at3; omega)
  have r1 : hit M T a = 1 := by simp [hit,at3,len]
  rw [d.split] at b
  omega

theorem select (a3 : row M E a = 3) :
    total R (hit M E) = 0 ∧
    ∃ T : List I, T.Nodup ∧ T.length = 3 ∧ (∀ j ∈ T, j ∈ E) ∧
      row M T a = 3 ∧ total T (v M R C E) ≤ 2 := by
  obtain ⟨j,mj,k,mk,jk,aT,low⟩ := d.miss a3
  have mk' : k ∈ E.erase j := d.ne.mem_erase_iff.mpr ⟨jk.symm,mk⟩
  let T := (E.erase j).erase k
  have len : T.length = 3 := by
    unfold T
    rw [List.length_erase_of_mem mk',List.length_erase_of_mem mj,d.le]
  have sub (l : I) (m : l ∈ T) : l ∈ E :=
    List.mem_of_mem_erase (List.mem_of_mem_erase m)
  have lb := d.bounds.1
  rw [peel mj,peel mk'] at lb
  have mx := upper (s:=T) (f:=u M R E) (g:=fun _ => 3) (fun l m => d.cap l (sub l m))
  rw [tot_const,len] at mx
  unfold T at mx
  have none : total R (hit M E) = 0 := by omega
  refine ⟨none,T,(d.ne.erase j).erase k,len,sub,aT,?_⟩
  have vb' := upper (s:=T) (f:=fun l => v M R C E l + 2 * u M R E l)
    (g:=fun _ => 6) (fun l m => d.vb none l (sub l m))
  rw [tot_add,tot_mul,tot_const,len] at vb'
  unfold T at vb' ⊢
  omega
end Setup
end PairTen
#print axioms PairTen.Setup.select
#print axioms PairTen.Setup.extEq
