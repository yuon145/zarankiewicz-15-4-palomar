module
public import Std
@[expose] public section


namespace ChooseMasks

/-- Enumerate in increasing numerical order. The first list omits the top
bit, and the second prefixes a one to each mask with one fewer set bit. -/
def masks : Nat → Nat → List Nat
  | 0, 0 => [0]
  | 0, _+1 => []
  | n+1, 0 => masks n 0
  | n+1, k+1 => masks n (k+1) ++ (masks n k).map (fun y => 2^n + y)

def count (n x : Nat) := ((List.range n).filter (fun j => x.testBit j)).length

theorem count_low {n x : Nat} (h : x < 2^n) :
    count (n+1) x = count n x := by
  simp [count,List.range_succ,Nat.testBit_lt_two_pow h]

theorem count_high {n x : Nat} (h : x < 2^n) :
    count (n+1) (2^n + x) = count n x + 1 := by
  have eq := List.filter_congr (l := List.range n)
    (p := fun j => (2^n + x).testBit j) (q := fun j => x.testBit j)
    (fun _ hj => Nat.testBit_two_pow_add_gt (List.mem_range.mp hj) x)
  simp [count,List.range_succ,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h,eq]

theorem mem_step (n k x : Nat) :
    x ∈ masks (n+1) k ↔ x ∈ masks n k ∨
      ∃ y l, y ∈ masks n l ∧ k = l+1 ∧ x = 2^n + y := by
  cases k with
  | zero => simp [masks]
  | succ k =>
    rw [masks,List.mem_append,List.mem_map]
    constructor
    · rintro (lo|⟨y,hy,e⟩)
      · exact Or.inl lo
      · exact Or.inr ⟨y,k,hy,rfl,e.symm⟩
    · rintro (lo|⟨y,l,hy,e,hx⟩)
      · exact Or.inl lo
      · have : l = k := by omega
        subst l
        exact Or.inr ⟨y,hy,hx.symm⟩

theorem mem_masks (n k x : Nat) :
    x ∈ masks n k ↔ x < 2^n ∧ count n x = k := by
  induction n generalizing k x with
  | zero =>
    cases k <;> simp [masks,count] <;> omega
  | succ n ih =>
    rw [mem_step,Nat.pow_succ]
    constructor
    · rintro (lo|⟨y,l,hy,rfl,rfl⟩)
      · obtain ⟨bound,e⟩ := (ih _ _).mp lo
        exact ⟨by omega,(count_low bound).trans e⟩
      · obtain ⟨bound,e⟩ := (ih _ _).mp hy
        exact ⟨by omega,by rw [count_high bound,e]⟩
    · rintro ⟨bound,rfl⟩
      by_cases low : x < 2^n
      · exact Or.inl ((ih _ _).mpr ⟨low,(count_low low).symm⟩)
      · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
        have hy : y < 2^n := by omega
        exact Or.inr ⟨y,count n y,(ih _ _).mpr ⟨hy,rfl⟩,count_high hy,rfl⟩

theorem masks14 (x : Nat) :
    x ∈ masks 14 10 ↔ x < 16384 ∧ ((List.range 14).filter (fun j => x.testBit j)).length = 10 :=
  mem_masks 14 10 x

/-- Pascal recurrence for the size; the closed check never materializes a mask. -/
def size : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => size n 0
  | n+1, k+1 => size n (k+1) + size n k

theorem length_masks (n k : Nat) : (masks n k).length = size n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [masks,size,ih]

theorem length14 : (masks 14 10).length = 1001 := by
  rw [length_masks]
  decide

theorem sorted (n k : Nat) : (masks n k).Pairwise (· < ·) := by
  induction n generalizing k with
  | zero => cases k <;> simp [masks]
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      rw [masks,List.pairwise_append,List.pairwise_map]
      refine ⟨ih _,(ih k).imp (fun {_ _} h => Nat.add_lt_add_left h _),?_⟩
      intro a ha b hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact Nat.lt_of_lt_of_le ((mem_masks _ _ _).mp ha).1 (Nat.le_add_right _ _)

theorem nodup (n k : Nat) : (masks n k).Nodup :=
  (sorted n k).imp (fun {_ _} h => Nat.ne_of_lt h)

end ChooseMasks
