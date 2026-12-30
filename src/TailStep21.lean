module
public import Facts21
@[expose] public section


/-! The five masks that contain bit 7 form a sorted suffix. Use
the full list of 19 initially possible values; thereafter remove
only ordering failures and explicit triple failures. -/
namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM

def tailDom21 : List Nat :=
  [133,134,137,138,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224]

def nextTail21 (P : List Nat) (a : Nat) (xs : List Nat) :=
  xs.filter (fun b => decide (a ≤ b) &&
    P.all (fun m => decide (5 ≤ pc 8 (m ||| a ||| b))))

def tailGen21 : Nat → List Nat → List Nat → List (List Nat)
  | 0,_,_ => [[]]
  | n+1,P,xs =>
    xs.flatMap (fun a => (tailGen21 n (P ++ [a]) (nextTail21 P a xs)).map (a :: ·))

def tailPart21 (a : Nat) :=
  (tailGen21 4 ([3,12,21] ++ [a]) (nextTail21 [3,12,21] a tailDom21)).map (a :: ·)

theorem tailGen_sound21 (n : Nat) (P T xs : List Nat)
    (sz : T.length = n) (mem : T ⊆ xs)
    (ord : T.Pairwise (· ≤ ·)) (tr : Triple (P ++ T)) :
    T ∈ tailGen21 n P xs := by
  induction n generalizing P T xs with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero sz
    rw [h,tailGen21]
    exact List.mem_cons_self
  | succ n ih =>
    cases T with
    | nil => simp at sz
    | cons a T =>
      rw [tailGen21]
      refine List.mem_flatMap.mpr ⟨a,mem List.mem_cons_self,
        List.mem_map.mpr ⟨T,?_,rfl⟩⟩
      obtain ⟨le,t⟩ := List.pairwise_cons.mp ord
      apply ih _ _ _ (Nat.succ.inj sz) _ t
      · rw [List.append_assoc]; exact tr
      · intro b hb
        apply List.mem_filter.mpr
        refine ⟨mem (List.mem_cons_of_mem a hb),Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (le b hb),List.all_eq_true.mpr ?_⟩⟩
        intro m hm
        exact decide_eq_true (tr m a b ((List.singleton_sublist.mpr hm).append
          ((List.singleton_sublist.mpr hb).cons_cons a)))

theorem tailDomain21 : ∀ m : Fin 256, 128 ≤ m.val → pc 8 m.val = 3 → m.val ∉ doubles21 →
    5 ≤ pc 8 (3 ||| 12 ||| m.val) → 5 ≤ pc 8 (3 ||| 21 ||| m.val) →
    5 ≤ pc 8 (12 ||| 21 ||| m.val) → m.val ∈ tailDom21 := by decide +kernel

theorem tailParts21 (Y : List Nat) (len : Y.length = 5)
    (ok : ∀ m ∈ Y, 128 ≤ m ∧ m < 256 ∧ pc 8 m = 3 ∧ m ∉ doubles21)
    (ord : Y.Pairwise (· ≤ ·)) (tr : Triple ([3,12,21] ++ Y)) :
    Y ∈ tailDom21.flatMap tailPart21 := by
  have mem : Y ⊆ tailDom21 := by
    intro m hm
    obtain ⟨lo,hi,wt,none⟩ := ok m hm
    have q := List.singleton_sublist.mpr hm
    exact tailDomain21 ⟨m,hi⟩ lo wt none
      (tr 3 12 m (((q.cons 21).cons_cons 12).cons_cons 3))
      (tr 3 21 m (((q.cons_cons 21).cons 12).cons_cons 3))
      (tr 12 21 m (((q.cons_cons 21).cons_cons 12).cons 3))
  have step := tailGen_sound21 5 [3,12,21] Y tailDom21 len mem ord tr
  rw [tailGen21] at step
  unfold tailPart21
  exact step

end Review74
#print axioms Review74.tailParts21
