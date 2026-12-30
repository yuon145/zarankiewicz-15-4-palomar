module
public import WValid
public import NineSound
public import NineCuts
public import WScreen
public import WFastStep
public import WTable
public import WBudget
@[expose] public section


/- A certified traversal. A branch must offer every possible next bit.
A call to another module must match the entire prefix and the mask,
and is admissible only if the entire list of premises has been proved. -/
namespace Nine.Wide
inductive Walk where
  | done (index : Nat)
  | cut (rows cols : List Nat)
  | link (i : Nat)
  | node (mode : Nat) (kids : List (Nat × Walk))

abbrev Tasks := List (List Nat × Nat)
def permissible (m : Nat) (P : List Nat) (V : Nat) := 
  if m = 0 then V else if m = 1 then budgetScreen P V else screen P V

theorem permissible_ok {P T : List Nat} {x V : Nat} (m : Nat)
    (v : Valid (P ++ x::T)) (o : Optimal (P ++ x::T)) (s : Sorted (P ++ x::T))
    (b : V.testBit x = true) : (permissible m P V).testBit x = true := by
  unfold permissible
  split
  · exact b
  split
  · exact budgetScreen_ok v s b
  · exact screen_ok v o s b

def opts (kids : List (Nat × Walk)) := combine (fun p => 1 <<< p.1) kids
def checkWalk (L : Tasks) (P : List Nat) (V : Nat) : Nat → Walk → Bool
  | 0, _ => false
  | _+1, .done i => P.length == 14 && decide (i < 1583) && P == terminal i
  | _+1, .cut W Q => speed9 P W Q
  | _+1, .link i => L[i]? == some (P,V)
  | k+1, .node m kids =>
    let A := permissible m P V
    decide (P.length < 14) && ((A &&& opts kids) == A) &&
      kids.all (fun r => checkWalk L (P ++ [r.1]) (stepFast P V r.1) k r.2)

def Listed (D : List Nat) : Prop := ∃ i, i < 1583 ∧ D = terminal i
def Job (P : List Nat) (V : Nat) : Prop :=
  ∀ T, Valid (P ++ T) → Optimal (P ++ T) → Sorted (P ++ T) →
    (∀ x ∈ T, V.testBit x = true) → Listed (P ++ T)
def Solved (L : Tasks) := ∀ p ∈ L, Job p.1 p.2

theorem nilJobs : Solved [] := by simp [Solved]
theorem moreJobs {P V L} (h : Job P V) (t : Solved L) : Solved ((P,V)::L) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact h
  · exact t _ m

theorem opts_has {kids : List (Nat × Walk)} {x : Nat}
    (bit : (opts kids).testBit x = true) : ∃ p, (x,p) ∈ kids := by
  obtain ⟨⟨a,p⟩,mem,b⟩ := (combine_bit _ _ _).mp bit
  change ((1:Nat) <<< a).testBit x = true at b
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at b
  exact ⟨p,b ▸ mem⟩

theorem checkWalk_sound {L : Tasks} {P : List Nat} {V n : Nat} {w : Walk}
    (ok : checkWalk L P V n w = true) (links : Solved L) : Job P V := by
  induction n generalizing P V w with
  | zero => simp [checkWalk] at ok
  | succ n ih =>
    intro T v o s prev
    have len := v.len
    rw [List.length_append] at len
    cases w with
    | done i =>
      simp only [checkWalk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      have t : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [t,List.append_nil]
      exact ⟨i,ok.1.2,ok.2⟩
    | cut W Q =>
      change speed9 P W Q = true at ok
      exact False.elim (shrink9_no o.prefix (fun a m => v.bd a (List.mem_append_left T m))
        (speed9_sound ok))
    | link i =>
      simp only [checkWalk,beq_iff_eq] at ok
      exact links (P,V) (List.mem_of_getElem? ok) T v o s prev
    | node mode kids =>
      simp only [checkWalk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨lt,cover⟩,kids_ok⟩ := ok
      cases T with
      | nil => simp at len; omega
      | cons x X =>
        have bit := permissible_ok mode v o s (prev x List.mem_cons_self)
        have allBits := congrArg (fun z : Nat => z.testBit x) cover
        simp only [Nat.testBit_and,bit,Bool.true_and] at allBits
        obtain ⟨p,m⟩ := opts_has allBits
        have kid : checkWalk L (P ++ [x]) (stepFast P V x) n p = true :=
          List.all_eq_true.mp kids_ok (x,p) m
        have next := ih kid X
        rw [stepFast_eq] at next
        simp only [List.append_assoc,List.singleton_append] at next
        exact next v o s (step_ok v s prev)
end Nine.Wide
#print axioms Nine.Wide.checkWalk_sound
