module
public import NineCheck
public import NineGood
@[expose] public section

namespace Nine
open MasksTail TailSuffices

theorem combine_bit {α : Type} (f : α → Nat) (ts : List α) (x : Nat) :
    (combine f ts).testBit x = true ↔ ∃ t ∈ ts, (f t).testBit x = true := by
  induction ts with
  | nil => simp [combine]
  | cons t ts ih => simp [combine,Nat.testBit_or,ih]

theorem cut_no {C X : List Nat} {x t : Nat} (ct : cutOK C t = true)
    (safe : Good (x :: (X ++ C))) (bound : x < 16384)
    (has : (supers (qset t)).testBit x = true) : False := by
  simp only [cutOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at ct
  obtain ⟨⟨⟨⟨⟨ij,jk⟩,kc⟩,b⟩,large⟩,sub⟩ := ct
  have eq := (super_bit _ _ b bound).mp has
  have good := hit safe _ _ _ ij jk kc
  let m := C[ii t]! &&& (C[jj t]! &&& C[kk t]!)
  have less : x &&& m < 16384 := Nat.lt_of_le_of_lt Nat.and_le_left bound
  have small := ok_and (qset t) (x &&& m) less good
  rw [Nat.and_comm (qset t),Nat.and_assoc,show m &&& qset t = qset t from sub,eq] at small
  exact Bool.noConfusion (small.symm.trans large)

theorem ban_no {C X cuts : List Nat} (ok : cuts.all (cutOK C) = true)
    (h : Good (X ++ C)) (bd : ∀ x ∈ X, x < 16384) :
    ∀ x ∈ X, (ban cuts).testBit x ≠ true := by
  induction X with
  | nil => simp
  | cons y ys ih =>
    intro x mem haveX
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨t,ht,bit⟩ := (combine_bit _ _ _).mp haveX
      exact cut_no (List.all_eq_true.mp ok t ht) (X:=ys) h (bd _ (by simp)) bit
    · exact ih (good_cons h).2 (fun i m => bd _ (by simp [m])) x later haveX

theorem offer_has {kids : List (Nat × Pr)} {x : Nat}
    (bit : (offer kids).testBit x = true) : ∃ p, (x,p) ∈ kids := by
  obtain ⟨⟨a,p⟩,mem,b⟩ := (combine_bit _ _ _).mp bit
  change ((1:Nat) <<< a).testBit x = true at b
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at b
  exact ⟨p,b ▸ mem⟩

theorem prune_no (w : List Nat) {C X : List Nat} {A : Nat} {p : Pr}
    (good : Good (X ++ C)) (bd : ∀ x ∈ X, x < 16384) (sizes : X.map ClearBits.pop = w)
    (prev : ∀ x ∈ X, A.testBit x ≠ true) (done : prune C A w p = true) : False := by
  induction w generalizing C X A p with
  | nil => simp [prune] at done
  | cons k ks ih =>
    cases p with
    | mk cuts kids =>
      simp only [prune,Bool.and_eq_true,beq_iff_eq] at done
      obtain ⟨⟨ok,cover⟩,pass⟩ := done
      let B := A ||| ban cuts
      have none : ∀ x ∈ X, B.testBit x ≠ true := by
        intro x hx e
        rw [show B = A ||| ban cuts from rfl,Nat.testBit_or,Bool.or_eq_true] at e
        exact e.elim (prev x hx) (ban_no ok good bd x hx)
      obtain ⟨x,Y,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp sizes
      have hx : x ∈ x::Y := by simp
      have hp := (pool_bit (ClearBits.pop x) x).mpr ⟨bd x hx,rfl⟩
      have e := congrArg (fun n : Nat => n.testBit x) cover
      simp only [Nat.testBit_and,hp,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at e
      have step : (offer kids).testBit x = true :=
        e.resolve_left (fun h => none x hx (by simpa only [B,Nat.testBit_or,Bool.or_eq_true] using h))
      obtain ⟨p,m⟩ := offer_has step
      exact ih (C:=x::C) (X:=Y) (A:=B) (p:=p) (roll (X:=Y) (C:=C) good)
        (fun i hi => bd i (by simp [hi])) rfl (fun i hi => none i (by simp [hi]))
        (List.all_eq_true.mp pass _ m)

theorem tested_no {C X w : List Nat} {p : Pr} (g : Good (X ++ C))
    (b : ∀ x ∈ X, x < 16384) (wts : X.map ClearBits.pop = w)
    (c : checkAt C w p = true) : False := prune_no w g b wts (A:=0) (by simp) c

theorem block_no {D : List Nat} {p : Plan} (ok : proveBlock D p = true)
    {T : Nat} (mass : cost D + T = 154) :
    T ≤ 95 ∧ ∀ X : List Nat, (∀ x ∈ X, x < 16384) →
      ExactDemand T (X.map ClearBits.pop) → Good (X ++ columns D) → False := by
  cases p with
  | lo a b =>
    simp only [proveBlock,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨e,x⟩,y⟩ := ok
    refine ⟨by omega,?_⟩
    intro X bd demand g
    rcases demand with ⟨_,l|l⟩|⟨t,_⟩
    · exact tested_no g bd l x
    · exact tested_no g bd l y
    · omega
  | hi a b c =>
    simp only [proveBlock,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨e,x⟩,y⟩,z⟩ := ok
    refine ⟨by omega,?_⟩
    intro X bd demand g
    rcases demand with ⟨t,_⟩|⟨_,l|l|l⟩
    · omega
    · exact tested_no g bd l x
    · exact tested_no g bd l y
    · exact tested_no g bd l z
end Nine
#print axioms Nine.block_no
