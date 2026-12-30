module
public import MaskEncoding
@[expose] public section


/-! The E > 5 abort guard in degree8.cpp is unreachable on a list
satisfying the inner triple condition. Distinct positions are used even
for equal masks. All counts involve only the eight least significant bits. -/
namespace Phase72
open Z15Review71
namespace DM

def sm (L : List Nat) (f : Nat → Nat) := (L.map f).sum

theorem sm_cons (a : Nat) (L : List Nat) (f : Nat → Nat) :
    sm (a :: L) f = f a + sm L f := by simp [sm]

theorem sm_append (P Q : List Nat) (f : Nat → Nat) :
    sm (P ++ Q) f = sm P f + sm Q f := by simp [sm]

theorem sm_const (L : List Nat) (c : Nat) : sm L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sm]
  | cons a L ih => rw [sm_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem sm_add (L : List Nat) (f g : Nat → Nat) :
    sm L (fun i => f i + g i) = sm L f + sm L g := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sm_cons,ih,sm_cons,sm_cons]; omega

theorem sm_mul (L : List Nat) (n : Nat) (f : Nat → Nat) :
    sm L (fun i => n * f i) = n * sm L f := by
  induction L with
  | nil => simp [sm]
  | cons a L ih => rw [sm_cons, ih, sm_cons, Nat.mul_add]

theorem sm_mono {L : List Nat} {f g : Nat → Nat}
    (h : ∀ i ∈ L, f i ≤ g i) : sm L f ≤ sm L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [sm_cons,sm_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem a hi))

theorem sm_congr {L : List Nat} {f g : Nat → Nat}
    (h : ∀ i ∈ L, f i = g i) : sm L f = sm L g :=
  Nat.le_antisymm (sm_mono fun i hi => Nat.le_of_eq (h i hi)) (sm_mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem sm_swap (L J : List Nat) (f : Nat → Nat → Nat) :
    sm L (fun i => sm J (f i)) = sm J (fun j => sm L (fun i => f i j)) := by
  induction L with
  | nil => simp [show ∀ f, sm [] f = 0 from fun _ => rfl,sm_const]
  | cons a L ih => simp only [sm_cons,sm_add,ih]

def bit (x j : Nat) := if x.testBit j then 1 else 0

theorem pc_eq_sum (n x : Nat) : pc n x = sm (List.range n) (bit x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pc, List.range_succ_eq_map, sm_cons, ih]
    have h0 : bit x 0 = x % 2 := by
      simp only [bit,Nat.testBit_zero,decide_eq_true_eq]; split <;> omega
    rw [h0]
    unfold sm
    simp only [List.map_map,Function.comp_def,bit,Nat.testBit_succ]
    rfl

def share (a b : Nat) := sm (List.range 8) (fun j => bit a j * bit b j)

theorem share_diag (a : Nat) : share a a = pc 8 a := by
  rw [pc_eq_sum,share]
  apply sm_congr
  intro j _
  unfold bit
  split <;> decide

theorem packing (a b c : Nat) :
    pc 8 (a ||| b ||| c) + share a b + share a c ≤ pc 8 a + pc 8 b + pc 8 c := by
  simp only [pc_eq_sum,share,← sm_add]
  apply sm_mono
  intro j _
  simp only [bit,Nat.testBit_or]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> decide

/-- A single selected occurrence a can be removed at any position.
Reinserting it amongst two other occurrences preserves their union. -/
theorem insert_two {P S : List Nat} {a b c : Nat}
    (trip : ∀ x y z : Nat, [x,y,z].Sublist (P ++ a :: S) → 5 ≤ pc 8 (x ||| y ||| z))
    (h : [b,c].Sublist (P ++ S)) : 5 ≤ pc 8 (a ||| b ||| c) := by
  obtain ⟨L,R,hLR,hL,hR⟩ := List.sublist_append_iff.mp h
  have lifted := hL.append (hR.cons_cons a)
  rcases List.cons_eq_append_iff.mp hLR with ⟨rfl,rfl⟩ | ⟨T,rfl,e⟩
  · exact trip a b c lifted
  rcases List.cons_eq_append_iff.mp e with ⟨rfl,rfl⟩ | ⟨U,rfl,eu⟩
  · rw [Nat.or_comm a b]
    exact trip b a c lifted
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eu.symm
  rw [Nat.or_assoc,Nat.or_comm a]
  exact trip b c a lifted

/-- If the sum of every two distinct occurrences is at most one,
then at most one occurrence is nonzero and it is one. -/
theorem sum_pair (L : List Nat) (f : Nat → Nat) (hl : 2 ≤ L.length)
    (hp : ∀ b c, [b,c].Sublist L → f b + f c ≤ 1) : sm L f ≤ 1 := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [sm_cons]
    have per : ∀ c ∈ L, f b + f c ≤ 1 := fun c hc =>
      hp b c ((List.singleton_sublist.mpr hc).cons_cons b)
    by_cases ht : 2 ≤ L.length
    · by_cases hb : f b = 0
      · rw [hb,Nat.zero_add]
        exact ih ht (fun x y h => hp x y (h.cons b))
      have z : sm L f = sm L (fun _ => 0) := sm_congr (fun c hc => by
        have := per c hc
        omega)
      rw [z,sm_const,Nat.mul_zero,Nat.add_zero]
      cases L with
      | nil => contradiction
      | cons c L =>
        have := per c List.mem_cons_self
        omega
    · cases L with
      | nil => simp at hl
      | cons c L =>
        have zer : L = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at ht
          omega)
        subst L
        simpa [sm] using per c List.mem_cons_self

def colHits (L : List Nat) (j : Nat) := sm L (fun i => bit i j)

/-- In a list of rows of weight two, each row meets all the other rows
in at most one place in total. With its own two bits the bound is three. -/
theorem per_row {L : List Nat} (hl : 3 ≤ L.length)
    (hw : ∀ x ∈ L, pc 8 x = 2)
    (trip : ∀ x y z : Nat, [x,y,z].Sublist L → 5 ≤ pc 8 (x ||| y ||| z))
    (a : Nat) (ha : a ∈ L) : sm L (share a) ≤ 3 := by
  have wa := hw a ha
  obtain ⟨P,S,e⟩ := List.mem_iff_append.mp ha
  subst L
  have len : 2 ≤ (P ++ S).length := by
    simp only [List.length_append, List.length_cons] at hl ⊢
    omega
  have other : ∀ x ∈ P ++ S, pc 8 x = 2 := by
    intro x hx
    apply hw
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append.mpr (Or.inl h)
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a h))
  have pairs : ∀ b c, [b,c].Sublist (P ++ S) → share a b + share a c ≤ 1 := by
    intro b c h
    have wb := other b (h.subset List.mem_cons_self)
    have wc := other c (h.subset (List.mem_cons_of_mem b List.mem_cons_self))
    have := insert_two trip h
    have := packing a b c
    omega
  have t := sum_pair _ _ len pairs
  rw [sm_append] at t
  rw [sm_append,sm_cons,share_diag,wa]
  omega

theorem sq_count (L : List Nat) :
    sm L (fun a => sm L (share a)) = sm (List.range 8) (fun j => colHits L j * colHits L j) := by
  have e : ∀ a, sm L (share a) =
      sm (List.range 8) (fun j => bit a j * colHits L j) := by
    intro a
    unfold share
    rw [sm_swap L (List.range 8) (fun b j => bit a j * bit b j)]
    simp only [sm_mul,colHits]
  simp only [e]
  rw [sm_swap L (List.range 8) (fun a j => bit a j * colHits L j)]
  apply sm_congr
  intro j _
  simp only [Nat.mul_comm (bit _ _) (colHits L j)]
  exact sm_mul L (colHits L j) (fun a => bit a j)

theorem squareLow (d : Nat) : 3*d ≤ d*d + 2 := by
  by_cases hd : 3 ≤ d
  · exact Nat.le_trans (Nat.mul_le_mul_right d hd) (Nat.le_add_right _ _)
  · have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases e with rfl | rfl | rfl <;> decide

theorem max_five (L : List Nat) (hw : ∀ x ∈ L, pc 8 x = 2)
    (trip : ∀ a b c : Nat, [a,b,c].Sublist L → 5 ≤ pc 8 (a ||| b ||| c)) :
    L.length ≤ 5 := by
  apply Nat.le_of_not_gt
  intro big
  have hi := sm_mono (L := L) (f := fun a => sm L (share a)) (g := fun _ => 3)
    (per_row (by omega) hw trip)
  rw [sq_count,sm_const] at hi
  have mass : sm (List.range 8) (colHits L) = L.length * 2 := by
    have t := sm_congr (L := L) (f := pc 8) (g := fun _ => 2) hw
    rw [sm_const] at t
    have eq : sm L (pc 8) = sm L (fun a => sm (List.range 8) (bit a)) :=
      sm_congr (fun i _ => pc_eq_sum 8 i)
    rw [eq,sm_swap L (List.range 8) bit] at t
    exact t
  have lo := sm_mono (L := List.range 8) (f := fun j => 3 * colHits L j)
    (g := fun j => colHits L j * colHits L j + 2) (fun j _ => squareLow _)
  rw [sm_add,sm_mul,mass,sm_const,List.length_range] at lo
  omega

end DM

theorem double_miss_le_five (U : List Nat)
    (trip : ∀ a b c : Nat, [a,b,c].Sublist U → 5 ≤ pc 8 (a ||| b ||| c)) :
    (U.filter (fun m => decide (pc 8 m = 2))).length ≤ 5 := by
  apply DM.max_five
  · intro m hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro a b c h
    exact trip a b c (h.trans List.filter_sublist)

end Phase72
