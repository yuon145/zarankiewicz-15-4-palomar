module
public import Order8
@[expose] public section


namespace EightB

def tops : List (List Nat) :=
  [[896,608,536,518],
   [896,608,536,262],
   [896,608,536,262,69],
   [896,608,536,7],
   [896,608,280,134],
   [896,608,280,134,84],
   [896,608,280,134,84,42],
   [896,608,280,134,84,41],
   [896,608,280,134,81],
   [896,608,280,84],
   [896,608,280,70],
   [896,608,280,70,21],
   [896,608,280,7],
   [896,608,28,19]]

theorem count_tops :
    tops.length = 14 ∧ tops.Nodup ∧
    (tops.filter (fun p => p.length == 4)).length = 8 ∧
    (tops.filter (fun p => p.length == 5)).length = 4 ∧
    (tops.filter (fun p => p.length == 6)).length = 2 := by
  unfold tops
  decide +kernel
theorem tops_length (P : List Nat) (h : P ∈ tops) : 4 ≤ P.length ∧ P.length ≤ 6 := by
  apply (show ∀ q ∈ tops, 4 ≤ q.length ∧ q.length ≤ 6 from by unfold tops; decide +kernel) P h

end EightB
