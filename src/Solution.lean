module
import Exact15

/-- Among 15 × 15 Boolean matrices with no all-true 4 × 4 submatrix,
the maximum number of true entries is 145. The two injections allow
arbitrary choices of four distinct rows and four distinct columns. -/
public theorem Zarankiewicz15.exact_15_4 :
    (∃ M : Fin 15 → Fin 15 → Bool,
      ¬ (∃ r c : Fin 4 → Fin 15, Function.Injective r ∧ Function.Injective c ∧
        ∀ i j : Fin 4, M (r i) (c j) = true) ∧
      ((List.finRange 15).flatMap fun i => (List.finRange 15).map (M i)).count true = 145) ∧
    (∀ M : Fin 15 → Fin 15 → Bool,
      ¬ (∃ r c : Fin 4 → Fin 15, Function.Injective r ∧ Function.Injective c ∧
        ∀ i j : Fin 4, M (r i) (c j) = true) →
      ((List.finRange 15).flatMap fun i => (List.finRange 15).map (M i)).count true ≤ 145) :=
  by exact Zarankiewicz15.by_injections
