module
public import Structure24
@[expose] public section


/-! Join by the entire column deficit vector plus length. The forward
    implication uses only addition, so injectivity of this key is not
    needed. Additional pairs would have to pass the checked screen. -/
namespace Phase75
open Phase72 Phase73 Phase72.DM Z15Review71

def cell24 (m : Nat) : Nat := sm (List.range 8) (fun j => 32^j * bit m j)
def key24 (W : List Nat) : Nat := W.length * 1099511627776 + sm W cell24
def massTarget24 : Nat := 14 * 1099511627776 + 0x294A5294A5
def holes (n : Nat) : List Nat :=
  match n with
  | 0 => [0]
  | k+1 => (List.range 8).flatMap (fun j => (holes k).map (32^j + ·))

theorem key_add (P Q : List Nat) : key24 (P ++ Q) = key24 P + key24 Q := by
  rw [key24,List.length_append,sm_append,Nat.add_mul,key24,key24]; omega

theorem hole_add (j n v : Nat) (hj : j < 8) (hv : v ∈ holes n) :
    32^j + v ∈ holes (n+1) := by
  rw [holes,List.mem_flatMap]
  exact ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨v,hv,rfl⟩⟩

theorem holes_deg (J : List Nat) (g : Nat → Nat) (hj : ∀ j ∈ J, j < 8) :
    sm J (fun j => 32^j * g j) ∈ holes (sm J g) := by
  induction J with
  | nil => exact List.mem_cons_self
  | cons j J ih =>
    have base := ih (fun q hq => hj q (List.mem_cons_of_mem _ hq))
    rw [sm_cons,sm_cons]
    generalize g j = a
    induction a with
    | zero => simpa using base
    | succ a ia =>
      rw [Nat.mul_succ, Nat.succ_add,Nat.add_comm (32^j*a),Nat.add_assoc]
      exact hole_add _ _ _ (hj j List.mem_cons_self) ia

theorem spare24 (W : List Nat) (len : W.length = 14)
    (cap : ∀ j, j < 8 → countCol W j ≤ 5) :
    ∃ v ∈ holes (40-cost 8 W), key24 W + v = massTarget24 := by
  let g := fun j => 5 - countCol W j
  have c : cost 8 W + sm (List.range 8) g = 40 := by
    rw [col_total,← sm_add]
    have := sm_congr (L := List.range 8) (f := fun j => countCol W j + g j)
      (g := fun _ => 5) (by intro j hj; dsimp [g]; have := cap j (List.mem_range.mp hj); omega)
    rw [this,sm_const,List.length_range]
  have a : sm W cell24 + sm (List.range 8) (fun j => 32^j * g j) = 0x294A5294A5 := by
    unfold cell24
    rw [sm_swap W (List.range 8) (fun m j => 32^j * bit m j),← sm_add]
    have e : sm (List.range 8) (fun j => 32^j * 5) = 0x294A5294A5 := by decide +kernel
    rw [← e]
    apply sm_congr
    intro j hj
    rw [sm_mul,← countCol_sum,← Nat.mul_add]
    have t : countCol W j + g j = 5 := by dsimp [g]; have := cap j (List.mem_range.mp hj); omega
    rw [t]
  rw [show 40 - cost 8 W = sm (List.range 8) g by omega]
  exact ⟨_,holes_deg _ g (fun j hj => List.mem_range.mp hj),
    by rw [key24,len,Nat.add_assoc,a]; rfl⟩

abbrev Pool := List (List Nat)
abbrev Keys := Nat → Pool

def packY (k n : Nat) (B : Pool) :=
  (B.filter fun y => decide (14 ≤ k + n + y.length + (k-2) ∧ k + n + y.length ≤ 14)).map
    fun y => (key24 y,y)
def match24 (K : Keys) (p : List Nat) (ys : List (Nat × List Nat)) : Pool :=
  ys.flatMap fun y =>
    (K (massTarget24 - key24 p - y.1)).map fun z => p ++ y.2 ++ z

def join24 (K : Keys) (P : List Nat) (B A : Pool) :=
  A.flatMap fun x => match24 K (P ++ x) (packY P.length x.length B)

def Covers (K : Keys) (k : Nat) (Z : List Nat) : Prop :=
  ∀ v ∈ holes (k-2-(cost 8 Z - 3*Z.length)), Z ∈ K (key24 Z + v)

theorem glue24 (P X Y Z : List Nat) (K : Keys) (A B : Pool)
    (px : X ∈ A) (py : Y ∈ B) (pz : Covers K P.length Z)
    (p : ∀ m ∈ P, pc 8 m = 2) (x : ∀ m ∈ X, pc 8 m = 3) (y : ∀ m ∈ Y, pc 8 m = 3)
    (z : ∀ m ∈ Z, 4 ≤ pc 8 m) (hz : Z.length + 2 ≤ P.length)
    (len : (P ++ X ++ Y ++ Z).length = 14)
    (cap : ∀ j, j < 8 → countCol (P ++ X ++ Y ++ Z) j ≤ 5) :
    P ++ X ++ Y ++ Z ∈ join24 K P B A := by
  obtain ⟨v,hv,t⟩ := spare24 _ len cap
  simp only [List.length_append] at len
  have c : ∀ T : List Nat, ∀ a, (∀ m ∈ T, pc 8 m = a) → cost 8 T = T.length * a := by
    intro T a hw
    exact (sm_congr (f := pc 8) (g := fun _ => a) hw).trans (sm_const _ _)
  have ex := (cost_lower 8 4 Z z).1
  rw [cost_append,cost_append,cost_append,c P _ p,c X _ x,c Y _ y,
    show 40 - (P.length*2 + X.length*3 + Y.length*3 + cost 8 Z) =
       P.length-2-(cost 8 Z-3*Z.length) by omega] at hv
  rw [key_add,key_add (P++X)] at t
  rw [join24,List.mem_flatMap]
  refine ⟨X,px,?_⟩
  rw [match24,List.mem_flatMap]
  refine ⟨(key24 Y,Y), List.mem_map.mpr ⟨Y,List.mem_filter.mpr ⟨py,decide_eq_true (by omega)⟩,rfl⟩,?_⟩
  have e : massTarget24 - key24 (P++X) - key24 Y = key24 Z + v := by omega
  exact List.mem_map.mpr ⟨Z, e.symm ▸ pz v hv,rfl⟩

theorem join_append (K : Keys) (P : List Nat) (B A C : Pool) :
    join24 K P B (A ++ C) = join24 K P B A ++ join24 K P B C := by
  simp only [join24,List.flatMap_append]

end Phase75
#print axioms Phase75.glue24
