module
public import SplitNine
public import Head26
public import Head37
public import Head38
@[expose] public section


namespace Review74
open Phase72 Phase73 Review72 Z15Review71 Phase72.DM
theorem present21 (d : Nat) (S Y : List Nat) (opt : Optimal (3::12::21::d::(S++Y)))
    (h : go (fun l => decide (l=3::12::21::d::(S++Y))) 14 [] rowPool 40 = true)
    (size : S.length = 5) (ord : (d::S).Pairwise (· ≤ ·)) (sub : (d::S) ⊆ smallRows21) :
    3::12::21::d::S ∈ prefixes21 := by
  have full := (facts21 (d::(S++Y)) h).2.2.1
  have tr := (facts21 (d::(S++Y)) h).2.2.2
  have part : Triple (core21 ++ d::S) := by
    intro a b c s
    exact tr a b c (s.trans (List.sublist_append_left _ Y))
  have fs := follow21_mem _ _ _ _ ord sub part
  have gen (t : AuditTree)
      (v : validate21 5 [3,12,21,d] (follow21 core21 d smallRows21) t = true) :
      3::12::21::d::S ∈ emit21 5 [3,12,21,d] t :=
    audited_prefix 5 [3,12,21,d] S Y _ t v size (List.pairwise_cons.mp ord).2 fs part opt full
  have f := force21 d (S++Y) opt h
  simp only [fourth21,List.mem_cons,List.not_mem_nil,or_false] at f
  simp only [prefixes21,List.mem_append]
  rcases f with rfl|rfl|rfl
  · have m := gen tree26 pass26
    rw [same26] at m
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl m))))
  · have m := gen tree37 pass37
    rw [same37] at m
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr m))))
  · have m := gen tree38 pass38
    rw [same38] at m
    exact Or.inl (Or.inl (Or.inl (Or.inr m)))
set_option maxRecDepth 5000 in
theorem prefix_count21 : prefixes21.length = 541 := by decide +kernel

end Review74
#print axioms Review74.present21
#print axioms Review74.prefix_count21
