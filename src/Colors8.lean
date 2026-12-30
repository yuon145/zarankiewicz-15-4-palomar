module
public import Bitmap8
public import ColorDefs8
@[expose] public section


/-!
A color consists of a six-element set of columns and an earlier row
whose holes lie in that set.  No two further rows can both be contained in it.
Covers may overlap. A greedy choice, deleting just one color per row, suffices.
-/
namespace EightB

private def covered8 (W : List Nat) (m : Nat) (c : Nat × Nat) : Prop :=
  c.2 ∈ W ∧ pc c.1 = 6 ∧ c.1 ||| c.2 = c.1 ∧ c.1 ||| m = c.1

private theorem pick8 {W : List Nat} {D m : Nat} {colors : List (Nat × Nat)}
    (h : D.testBit m = true) (hm : m < 1024) (a : paint8 W D colors = true) :
    ∃ c ∈ colors, covered8 W m c := by
  induction colors generalizing D with
  | nil =>
    simp only [paint8,beq_iff_eq] at a
    rw [a,Nat.zero_testBit] at h
    contradiction
  | cons c colors ih =>
    obtain ⟨b,z⟩ := c
    simp only [paint8,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    obtain ⟨⟨⟨⟨lt,pc6⟩,hz⟩,inc⟩,next⟩ := a
    cases e : (ok7 b).testBit m with
    | false => exact ⟨(b,z),List.mem_cons_self,hz,pc6,inc,sub6 b m lt hm pc6 e⟩
    | true =>
      have hit : (D &&& ok7 b).testBit m = true := by rw [Nat.testBit_and,h,e]; rfl
      obtain ⟨x,hx,sub⟩ := ih hit next
      exact ⟨x,List.mem_cons_of_mem _ hx,sub⟩

private theorem unique8 {W : List Nat} {m n : Nat} {c : Nat × Nat}
    (h : covered8 W m c) (g : covered8 W n c)
    (t : ∀ z ∈ W, 7 ≤ pc (z ||| m ||| n)) : False := by
  obtain ⟨hz,w,s,u⟩ := h
  have e : (c.2 ||| m ||| n) ||| c.1 = c.1 := by
    rw [Nat.or_comm _ c.1, ← Nat.or_assoc, ← Nat.or_assoc, s,u,g.2.2.2]
  have le : pc (c.2 ||| m ||| n) ≤ pc ((c.2 ||| m ||| n) ||| c.1) :=
    pc_le_or _ _ 14
  rw [e,w] at le
  exact Nat.not_le_of_lt (by decide : 6 < 7) (Nat.le_trans (t _ hz) le)

private theorem cap8 {W X : List Nat} {colors : List (Nat × Nat)}
    (t : ∀ m n, [m,n].Sublist X → ∀ z ∈ W, 7 ≤ pc (z ||| m ||| n))
    (h : ∀ m ∈ X, ∃ c ∈ colors, covered8 W m c) : X.length ≤ colors.length := by
  induction X generalizing colors with
  | nil => exact Nat.zero_le _
  | cons m X ih =>
    obtain ⟨c,hc,inc⟩ := h m List.mem_cons_self
    have r : X.length ≤ (colors.erase c).length := by
      apply ih (fun x y p => t x y (p.cons m))
      intro n hn
      obtain ⟨d,hd,v⟩ := h n (List.mem_cons_of_mem m hn)
      have ne : d ≠ c := by
        rintro rfl
        exact unique8 inc v (t m n ((List.singleton_sublist.mpr hn).cons_cons m))
      exact ⟨d,(List.mem_erase_of_ne ne).mpr hd,v⟩
    rw [List.length_erase_of_mem hc] at r
    have pos := List.length_pos_of_mem hc
    rw [List.length_cons]
    omega

theorem colors8_bound {W X Z : List Nat} {k D : Nat} {colors : List (Nat × Nat)}
    (v : Valid (W++X++Z) k) (h : ∀ x ∈ X, D.testBit x = true)
    (a : paint8 W D colors = true) : X.length ≤ colors.length := by
  apply cap8 (W:=W)
  · exact fun m n mn z hz => v.triple z m n
      (((List.singleton_sublist.mpr hz).append mn).trans (List.sublist_append_left _ _))
  · exact fun m hm => pick8 (h m hm) (v.bd m (by simp [hm])) a

end EightB
