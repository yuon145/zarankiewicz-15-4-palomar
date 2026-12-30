module
public import Glue24
@[expose] public section

namespace Review75
open Phase75
abbrev Tagged := List (Nat × List Nat)

def indexed48 (K : Keys) (P : List Nat) (T : Nat → Tagged) (A : Pool) :=
  A.flatMap fun x => match24 K (P++x) (T x.length)

theorem repack48 (K : Keys) (P : List Nat) (T : Nat → Tagged) (A B : Pool)
    (h : ∀ x ∈ A, x.length ≤ 7)
    (e : ∀ n : Fin 8, packY P.length n.val B = T n.val) :
    join24 K P B A = indexed48 K P T A := by
  rw [join24,indexed48,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  rw [e ⟨x.length,Nat.lt_succ_of_le (h x hx)⟩]

theorem indexed_append (K : Keys) (P : List Nat) (T : Nat → Tagged) (A B : Pool) :
    indexed48 K P T (A ++ B) = indexed48 K P T A ++ indexed48 K P T B := by
  simp only [indexed48,List.flatMap_append]

theorem pick48 (R : List Pool) (A : Pool) (start count : Nat)
    (h : A ∈ R) : ((A.drop start).take count) ⊆ R.flatten := by
  intro u hu
  exact List.mem_flatten.mpr ⟨A,h,List.drop_subset start A (List.take_subset count _ hu)⟩
end Review75
