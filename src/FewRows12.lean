module
public import NineBase
public import Pivot
@[expose] public section

namespace Ten.SignatureB
open Z15 Deletion Nine

theorem missed (M : Mat) (a : I) (R : List I) (f : I → Nat) :
    total (R.filter fun j => !(M a j)) f =
    total R (fun j => if M a j then 0 else f j) := by
  induction R with
  | nil => rfl
  | cons j R ih =>
    cases e : M a j <;> simp [List.filter,e,tot_cons,ih]

/-- Each missed incidence after the first is charged at most three.
The pointwise form avoids subtraction of a possibly negative count. -/
theorem fewRows12 {M : Mat} (h : Regular M 12 13) (cap : Cap M 12)
    (miss : ∀ a : I, 11 ≤ row M allLines a →
      6 ≤ total (Nine.outside M a) (fun j => col M allLines j - 9))
    {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : row M allLines a = 12) (hb : 11 ≤ row M allLines b)
    (hc : 11 ≤ row M allLines c) : False := by
  let D := fun i j => if M i j then 0 else col M allLines j - 9
  let p := fun j => M c j && (M a j && M b j)
  have m (i : I) (u : 11 ≤ row M allLines i) : 6 ≤ total allLines (D i) := by
    have q := miss i u
    rw [outside,missed] at q
    exact q
  have ma := m a (by omega)
  have mb := m b hb
  have mc := m c hc
  have t := triple_at_most_six M h.1.1 h.2.1.2 a b c ab ac.symm bc.symm
  rw [tripleCols,common,List.filter_filter] at t
  change (allLines.filter p).length ≤ 6 at t
  have q := upper (s:=allLines)
    (f:=fun j => D a j + D b j + D c j +
        3 * (bit M a j + bit M b j + bit M c j) + 3)
    (g:=fun j => col M allLines j + 3 * (if p j then 1 else 0)) (by
      intro j _
      have lo := h.2.1.2 j
      have hi := cap.2 j
      cases ea : M a j <;> cases eb : M b j <;> cases ec : M c j <;>
        simp [D,p,bit,ea,eb,ec] <;> omega)
  simp only [tot_add,tot_mul,tot_const,filter_count,show allLines.length = 15 from
    List.length_finRange, ← mass M allLines allLines] at q
  have w := h.1.2
  unfold weight at w
  unfold row at ha hb hc
  omega
end Ten.SignatureB
#print axioms Ten.SignatureB.fewRows12
