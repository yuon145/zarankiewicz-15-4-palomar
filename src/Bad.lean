module
public import MaskEncoding
@[expose] public section


/-! The per-column missing-entry bound used in the inner search.
'bad' is the OR accumulated by the loop over the eight bit positions.
This module proves its pruning is safe for every prefix of a valid list,
including repeated masks at distinct positions. -/
namespace Phase72

open Z15 Deletion Z15Review71

def countCol (P : List Nat) (k : Nat) := (P.filter (fun u => u.testBit k)).length

def badStep (P : List Nat) (b j : Nat) :=
  if 5 ≤ countCol P j then b ||| (1 <<< j) else b

def bad (P : List Nat) := (List.range 8).foldl (badStep P) 0

theorem count_update (P : List Nat) (m k : Nat) :
    countCol (P ++ [m]) k = countCol P k + (if m.testBit k then 1 else 0) := by
  unfold countCol
  rw [List.filter_append,List.length_append]
  cases e : m.testBit k <;> simp [e]

theorem bad_fold_bit (P J : List Nat) (b k : Nat) :
    (J.foldl (badStep P) b).testBit k = true ↔
      b.testBit k = true ∨ (k ∈ J ∧ 5 ≤ countCol P k) := by
  induction J generalizing b with
  | nil => simp
  | cons j J ih =>
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases e : k = j
    · subst k
      by_cases h : 5 ≤ countCol P j
      · simp [badStep,h,Nat.one_shiftLeft,Nat.testBit_or]
      · simp [badStep,h]
    · by_cases h : 5 ≤ countCol P j
      · simp [badStep,h,Nat.one_shiftLeft,Nat.testBit_or,e,Ne.symm e]
      · simp [badStep,h,e]

theorem bad_bit (P : List Nat) (k : Nat) :
    (bad P).testBit k = true ↔ k < 8 ∧ 5 ≤ countCol P k := by
  rw [bad,bad_fold_bit,List.mem_range,Nat.zero_testBit]
  simp

theorem bad_ok_iff (P : List Nat) (m : Nat) :
    m &&& bad P = 0 ↔ ∀ k : Nat, k < 8 → m.testBit k = true → countCol P k < 5 := by
  constructor
  · intro h k hk hm
    apply Nat.lt_of_not_ge
    intro big
    have he := congrArg (fun b : Nat => b.testBit k) h
    have hb := (bad_bit P k).mpr ⟨hk,big⟩
    simp only [Nat.testBit_and,hm,hb,Nat.zero_testBit,Bool.and_self] at he
    contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit,Bool.eq_false_iff,Nat.testBit_and,ne_eq,Bool.and_eq_true,bad_bit]
    rintro ⟨hm,hk,high⟩
    exact Nat.not_le_of_gt (h k hk hm) high

theorem bad_ok (P T : List Nat) (m : Nat)
    (h : ∀ k : Nat, k < 8 → countCol (P ++ m :: T) k ≤ 5) : m &&& bad P = 0 := by
  apply (bad_ok_iff P m).mpr
  intro k hk hm
  have hh := h k hk
  unfold countCol at hh ⊢
  rw [List.filter_append,List.length_append,
    List.filter_cons_of_pos (p := fun u : Nat => u.testBit k) hm,List.length_cons] at hh
  omega

theorem count_deficit (M : Mat) (a : I) (k : Nat) (hk : k < (inside M a).length) :
    countCol ((allLines.erase a).map (zeros M a)) k = deficit M a (inside M a)[k] := by
  rw [countCol,List.filter_map,List.length_map,deficit]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply,zeros,read_bit,List.getElem?_eq_getElem hk]
  rfl

theorem counts_from_deficit (M : Mat) (a : I) (ha : row M allLines a = 8)
    (hd : ∀ j ∈ inside M a, deficit M a j ≤ 5) :
    ∀ k : Nat, k < 8 → countCol ((allLines.erase a).map (zeros M a)) k ≤ 5 := by
  intro k hk
  have lt : k < (inside M a).length := by rw [inside_size M a ha]; exact hk
  rw [count_deficit M a k lt]
  exact hd _ (List.getElem_mem lt)

end Phase72
