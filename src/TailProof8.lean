module
public import TailCert8
@[expose] public section


namespace EightB.Tail

theorem with_ok {a d x : Nat} {S : List Nat}
    (hd : d.testBit x = true) (h : ∀ b ∈ S, (ok7 (a ||| b)).testBit x = true) :
    (withRow a S d).testBit x = true := by
  induction S generalizing d with
  | nil => exact hd
  | cons b T ih =>
    rw [withRow]
    apply ih
    · rw [Nat.testBit_and,hd,h b (by simp)]; rfl
    · exact fun c hc => h c (by simp [hc])

theorem pairs_ok {d x : Nat} {S : List Nat}
    (hd : d.testBit x = true)
    (h : ∀ a b, [a,b].Sublist S → (ok7 (a ||| b)).testBit x = true) :
    (pairs S d).testBit x = true := by
  induction S generalizing d with
  | nil => exact hd
  | cons a T ih =>
    rw [pairs]
    exact ih (with_ok hd (fun b hb => h a b ((List.singleton_sublist.mpr hb).cons_cons a)))
      (fun b c hbc => h b c (hbc.cons a))

theorem mark_ok (L : List Nat) (x : Nat) (h : (mark L).testBit x = true) : x ∈ L := by
  induction L with
  | nil => simp [mark] at h
  | cons y T ih =>
    rw [mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|ht
    · simp
    · exact List.mem_cons_of_mem y (ih ht)

variable (table : ∀ (a b : Nat), a < 1024 → b < 1024 →
  ((ok7 a).testBit b = true ↔ 7 ≤ pc (a ||| b)))
include table

theorem choices_ok {n x k : Nat} {S Z : List Nat} (v : Valid (S++x::Z) k)
    (e : n = Z.length + 1) (hz : ∀ m ∈ x::Z, 5 ≤ pc m) :
    (choices S n).testBit x = true := by
  have g := guard_ok v e (fullness_ok v hz e) (List.range 10)
    (fun j hj => List.mem_range.mp hj)
  rw [choices]
  split
  · rename_i h
    rw [eq_of_beq h] at g
    simp at g
  · apply pairs_ok g
    intro a b hab
    have sub : [a,b,x].Sublist (S++x::Z) :=
      hab.append (List.singleton_sublist.mpr (by simp : x ∈ x::Z))
    have ha := v.bd a (sub.subset (by simp))
    have hb := v.bd b (sub.subset (by simp))
    have hx := v.bd x (by simp)
    exact (table _ _ (Nat.or_lt_two_pow (n:=10) ha hb) hx).mpr (v.triple a b x sub)

variable (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50))
include mapOk

theorem check_ok {n : Nat} {S Z : List Nat} {t : Cert}
    (h : check n S t = true) (e : n = Z.length)
    (k : Nat) (v : Valid (S++Z) k) (s : Sorted (S++Z))
    (hz : ∀ m ∈ Z, 5 ≤ pc m) : EndOK (S++Z) k := by
  induction n generalizing S Z t with
  | zero =>
    have zz : Z = [] := List.length_eq_zero_iff.mp e.symm
    subst Z
    simp only [List.append_nil] at v s ⊢
    rw [check] at h
    exact leaf_ok mapOk h v s
  | succ n ih =>
    cases Z with
    | nil => simp at e
    | cons x Z =>
      cases t with
      | node xs =>
        rw [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        have hc := choices_ok table v (show n+1 = Z.length + 1 from e) hz
        rw [h.1] at hc
        obtain ⟨⟨y,t⟩,hy,ex⟩ := List.mem_map.mp (mark_ok _ _ hc)
        change y = x at ex
        subst y
        have child : check n (S++[x]) t = true := h.2 _ hy
        have eq : (S++[x])++Z = S++x::Z := by simp
        rw [←eq] at v s ⊢
        exact ih child (by simpa using e) v s (fun m hm => hz m (by simp [hm]))

theorem batch_ok {L : List (List Nat)} {ts : List Cert}
    (h : batch L ts = true) : ∀ W ∈ L, DoneAt W := by
  induction L generalizing ts with
  | nil => simp
  | cons S L ih =>
    cases ts with
    | nil => simp [batch] at h
    | cons t ts =>
      rw [batch,Bool.and_eq_true] at h
      intro W hm
      rcases List.mem_cons.mp hm with rfl|h'
      · intro Z k v s hz
        have l := v.len
        rw [List.length_append] at l
        exact check_ok table mapOk h.1 (by omega) k v s hz
      · exact ih h.2 W h'

end EightB.Tail
