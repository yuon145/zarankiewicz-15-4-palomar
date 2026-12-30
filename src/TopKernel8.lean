module
public import TopData8
@[expose] public section


/-!
A finite transition checker for the initial rows of deficit three.
For each possible last row m, either the new prefix occurs in the table,
or a row permutation and a column permutation strictly improve it.
Only pairs and triples containing that last occurrence need to be tested.
-/
namespace EightB

def shortTops : List (List Nat) :=
  [[], [896], [896,608], [896,112], [896,608,536], [896,608,280],
   [896,608,28], [896,112,14]]

def allTops := shortTops ++ tops
def triples8 := (List.range 1024).filter fun m => pc m == 3

def topCompatible (m : Nat) : List Nat → Bool
  | [] => true
  | x :: X =>
    decide (5 ≤ pc (x ||| m)) &&
    X.all (fun y => decide (7 ≤ pc (x ||| y ||| m))) && topCompatible m X

theorem topCompatible_sound {m : Nat} {P : List Nat}
    (pair : ∀ x ∈ P, 5 ≤ pc (x ||| m))
    (triple : ∀ x y, [x,y].Sublist P → 7 ≤ pc (x ||| y ||| m)) :
    topCompatible m P = true := by
  induction P with
  | nil => rfl
  | cons x X ih =>
    simp only [topCompatible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨⟨pair x List.mem_cons_self,
       fun y hy => triple x y ((List.singleton_sublist.mpr hy).cons_cons x)⟩,
       ih (fun y hy => pair y (List.mem_cons_of_mem _ hy))
         (fun y z sub => triple y z (sub.cons x))⟩

abbrev TopProof := Nat × List Nat × List Nat

def topStep (P : List Nat) (t : TopProof) : Bool :=
  let A := P ++ [t.1]
  decide (A ∈ allTops) ||
    (decide (t.2.1.Perm A) && decide (t.2.2.Perm (List.range 10)) &&
     smaller (t.2.1.map (remask t.2.2)) A)

def checkTops (P : List Nat) (C : List TopProof) : Bool :=
  ((triples8.filter fun m => topCompatible m P) == C.map Prod.fst) &&
  C.all (topStep P)

theorem checkTops_sound {P : List Nat} {C : List TopProof} (h : checkTops P C = true)
    {m k : Nat} {T : List Nat} (v : Valid ((P ++ [m]) ++ T) k)
    (o : Optimal ((P ++ [m]) ++ T)) (w : pc m = 3) :
    P ++ [m] ∈ allTops := by
  have sub := List.sublist_append_left (P++[m]) T
  have b := v.bd m (sub.subset (by simp))
  have hit : topCompatible m P = true := by
    apply topCompatible_sound
    · exact fun x hx => v.pair x m
        (((List.singleton_sublist.mpr hx).append (List.Sublist.refl [m])).trans sub)
    · exact fun x y xy => v.triple x y m ((xy.append (List.Sublist.refl [m])).trans sub)
  have mem : m ∈ triples8.filter (fun x => topCompatible x P) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr b,beq_iff_eq.mpr w⟩,hit⟩
  obtain ⟨eq,checks⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [beq_iff_eq.mp eq] at mem
  obtain ⟨⟨m',V,Q⟩,hc,e⟩ := List.mem_map.mp mem
  change m' = m at e
  subst m'
  have passed := List.all_eq_true.mp checks _ hc
  simp only [topStep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at passed
  rcases passed with yes|⟨⟨pv,pq⟩,bad⟩
  · exact yes
  · exact Bool.noConfusion ((o.prefix V Q pv pq).symm.trans bad)

theorem tops_loop
    (step : ∀ P ∈ allTops, ∃ C, checkTops P C = true)
    {A S T : List Nat} {k : Nat} (v : Valid ((A++S)++T) k) (o : Optimal ((A++S)++T))
    (i : A ∈ allTops) (w : ∀ m ∈ S, pc m = 3) : A++S ∈ allTops := by
  induction S generalizing A with
  | nil => simpa only [List.append_nil] using i
  | cons m S ih =>
    have eq : (A++m::S)++T = ((A++[m])++S)++T := by simp
    rw [eq] at v o
    obtain ⟨C,h⟩ := step A i
    have v' : Valid ((A++[m])++(S++T)) k := by rw [← List.append_assoc]; exact v
    have o' : Optimal ((A++[m])++(S++T)) := by rw [← List.append_assoc]; exact o
    have ha := checkTops_sound h v' o' (w m List.mem_cons_self)
    simpa only [List.append_assoc,List.singleton_append] using
      ih v o ha (fun x hx => w x (List.mem_cons_of_mem _ hx))

theorem tops_sound
    (step : ∀ P ∈ allTops, ∃ C, checkTops P C = true)
    {P T : List Nat} {k : Nat} (v : Valid (P++T) k) (o : Optimal (P++T))
    (w : ∀ m ∈ P, pc m = 3) (l : 4 ≤ P.length) : P ∈ tops := by
  have hit : P ∈ allTops := tops_loop (A := []) (S := P) (T := T) step v o List.mem_cons_self w
  rcases List.mem_append.mp hit with bad|yes
  · have sm := (by decide +kernel : ∀ p ∈ shortTops, p.length < 4) P bad
    omega
  · exact yes

end EightB
