module
public import TenFrontier
public import Digits
@[expose] public section


/-!
Bridge matrix entries to the masks tested by MasksTail. The hypotheses
allow arbitrary orderings of the fourteen residual rows and ten selected
columns. No distinctness assumption is made on the resulting masks.
-/
namespace EncodeTail
open TenFrontier TenPivot TenMark MasksTail Z15 Deletion ClearBits Digits

def encode (M : Mat) (R C : List I) :=
  R.map (fun i => addDigits (C.map (fun j => !(M i j))))

def support (M : Mat) (R : List I) (j : I) :=
  addDigits (R.map (fun i => M i j))

theorem columns_eq (M : Mat) (R C : List I) (hc : C.length = 10) :
    columns (encode M R C) = C.map (support M R) := by
  unfold columns encode support
  apply List.ext_getElem
  · simp [hc]
  · intro j hj hk
    have lt : j < C.length := by simpa only [List.length_map] using hk
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.map_map]
    apply congrArg addDigits
    apply List.map_congr_left
    intro i _
    change (!(addDigits (C.map (fun t => !(M i t)))).testBit j) = M i C[j]
    rw [get_digit _ j (by simpa only [List.length_map] using lt),
      List.getElem_map,Bool.not_not]

theorem pop_map {α : Type} (s : List α) (f : α → Bool) (hs : s.length ≤ 14) :
    pop (addDigits (s.map f)) = (s.filter f).length := by
  rw [pop_digits _ (by simpa only [List.length_map] using hs),List.filter_map,List.length_map]
  rfl

theorem support_pop (M : Mat) (a : I) (R : List I) (pr : R.Perm (rest a)) (j : I) :
    pop (support M R j) = col M (rest a) j := by
  have lr : R.length = 14 := pr.length_eq.trans (lenErase a)
  rw [support,pop_map _ _ (Nat.le_of_eq lr),
     (pr.filter (fun i => M i j)).length_eq]
  exact (filter_count (rest a) (fun i => M i j)).symm

theorem low_eq (M : Mat) (a : I) (R C : List I) (pr : R.Perm (rest a))
    (lc : C.length = 10) :
    low (columns (encode M R C)) =
      addDigits (C.map (fun j => col M (rest a) j == 8)) := by
  rw [columns_eq _ _ _ lc,low,List.map_map]
  simp only [Function.comp_def,support_pop M a R pr]

theorem complement {α : Type} (s : List α) (f : α → Bool) :
    (s.filter (fun j => !(f j))).length + (s.filter f).length = s.length := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    cases e : f j <;> simp only [List.filter,e,Bool.not_true,Bool.not_false,List.length_cons] <;>
      omega

theorem pop_zeros (M : Mat) (a : I) (C : List I) (pc : C.Perm (inside M a))
    (lc : C.length = 10) (i : I) :
    pop (addDigits (C.map fun j => !(M i j))) + row M (inside M a) i = 10 := by
  rw [pop_map _ _ (by omega),count_bit,← (pc.filter (M i)).length_eq,complement]
  exact lc

theorem low_hits (M : Mat) (a : I) (C : List I) (pc : C.Perm (inside M a))
    (lc : C.length = 10) (i : I) :
    let l := addDigits (C.map fun j => col M (rest a) j == 8)
    let d := addDigits (C.map fun j => !(M i j))
    pop l - pop (l &&& d) = row M (L M a) i := by
  let p := fun j => col M (rest a) j == 8
  have bound : C.length ≤ 14 := by omega
  have perm : (C.filter p).Perm (L M a) := pc.filter p
  change pop (addDigits (C.map p)) -
    pop (addDigits (C.map p) &&& addDigits (C.map fun j => !(M i j))) = _
  rw [and_digits,pop_map _ _ bound,pop_map _ _ bound,count_bit,← (perm.filter (M i)).length_eq]
  have cnt := complement (C.filter p) (M i)
  have eq : C.filter (fun j => p j && !(M i j)) =
      (C.filter p).filter (fun j => !(M i j)) := by
    rw [List.filter_filter]
    simp only [Bool.and_comm]
  rw [eq]
  omega

theorem mandatory_eq (M : Mat) (a : I) (R C : List I)
    (pr : R.Perm (rest a)) (pc : C.Perm (inside M a)) (lc : C.length = 10) :
    mandatory (encode M R C) = addDigits (R.map (mustHit M a)) := by
  unfold mandatory
  rw [low_eq M a R C pr lc]
  dsimp only [encode]
  rw [List.map_map]
  apply congrArg addDigits
  apply List.map_congr_left
  intro i _
  have zero := pop_zeros M a C pc lc i
  have test : (5 ≤ pop (addDigits (C.map fun j => !(M i j)))) =
      (row M (inside M a) i ≤ 5) := propext (by omega)
  simp only [Function.comp_def,low_hits M a C pc lc i,test,mustHit]

end EncodeTail
