module
public import Pivot
@[expose] public section


/-!
For a putative 146-point matrix of maximum line degree 11, study two
rows with exactly nine common columns. The internal block is defined
directly by filtering the source matrix. No finite list is assumed.
-/
namespace Nine
open Z15 Deletion

variable {M : Mat} {a b : I}

theorem K_fullCol (M : Mat) (ab : a ≠ b) (j : I) (hj : j ∈ common M a b) :
    col M allLines j = 2 + col M (others a b) j := by
  obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hj).2
  have mb := (List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)
  unfold col others
  rw [peel (memAll a), peel mb]
  simp only [bit, ha, hb, ↓reduceIte]
  omega

theorem K_minRow (M : Mat) (a b x : I) (len : (common M a b).length = 9)
    (hx : 9 ≤ row M allLines x) : 3 ≤ row M (common M a b) x := by
  have e := upper (s := allLines)
    (f := fun j => bit M x j + bit M a j * bit M b j)
    (g := fun j => 1 + bit M a j * bit M b j * bit M x j) (by
      intro j _
      cases h : M x j <;> cases ha : M a j <;> cases hb : M b j <;>
        simp [bit,h,ha,hb])
  have cm : meet M allLines a b = 9 := by
    rw [← filter_row,count_bit,List.filter_filter]
    simpa only [common,Bool.and_comm] using len
  have id : total allLines (fun j => bit M a j * bit M b j * bit M x j) =
      row M (common M a b) x := by
    rw [show (fun j => bit M a j * bit M b j * bit M x j) =
      (fun j => bit M a j * (bit M b j * bit M x j)) from by
        funext j; exact Nat.mul_assoc _ _ _]
    rw [show common M a b = (allLines.filter (M a)).filter (M b) from by
      simp [common,List.filter_filter,Bool.and_comm]]
    rw [filter_row]
    unfold meet
    induction allLines with
    | nil => rfl
    | cons j js ih =>
      cases ha : M a j <;> simp [List.filter, bit, ha] at * <;> exact ih
  rw [tot_add, tot_add, tot_const, show allLines.length = 15 from List.length_finRange,
    id] at e
  unfold meet at cm
  unfold row at hx
  omega

/-- A row of degree 11 prevents a triple of its columns meeting six rows. -/
theorem K_three_cap (h : Regular M 11 11) (ha : row M allLines a = 11)
    {i j k : I} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (hi : M a i = true) (hj : M a j = true) (hk : M a k = true) :
    (tripleCols (transpose M) i j k).length ≤ 5 := by
  have safe := safe_transpose M h.1.1
  have low : ColumnMin9 (transpose M) := h.2.1.1
  have bnd := triple_at_most_six _ safe low i j k ij ki kj
  have inside : a ∈ tripleCols (transpose M) i j k := by
    simp [tripleCols,common,transpose,memAll,hi,hj,hk]
  apply Nat.le_of_not_gt
  intro big
  have six : (tripleCols (transpose M) i j k).length = 6 := by omega
  have lowA := (triple_equality _ safe low i j k ij ki kj six).2 a inside
  change row M allLines a = 9 at lowA
  omega

theorem K_three (h : Regular M 11 11) (ab : a ≠ b) (ha : row M allLines a = 11)
    (i : I) (hi : i ∈ common M a b) (j : I) (hj : j ∈ common M a b)
    (k : I) (hk : k ∈ common M a b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ((others a b).filter fun x => M x i && M x j && M x k).length ≤ 3 := by
  obtain ⟨ai,bi⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hi).2
  obtain ⟨aj,bj⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hj).2
  obtain ⟨ak,bk⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hk).2
  have bd := K_three_cap h ha ij ik.symm jk.symm ai aj ak
  let p := fun x => M x i && M x j && M x k
  let S := (others a b).filter p
  have sub : a :: b :: S ⊆ tripleCols (transpose M) i j k := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · simp [tripleCols,common,transpose,memAll,ai,aj,ak]
    · simp [tripleCols,common,transpose,memAll,bi,bj,bk]
    · have e := (List.mem_filter.mp hx).2
      simp only [p, Bool.and_eq_true] at e
      simp [tripleCols,common,transpose,memAll,e.1.1,e.1.2,e.2]
  have nd : (a :: b :: S).Nodup := by
    have n : S.Nodup := List.filter_sublist.nodup (nodupOthers a b)
    have na : a ∉ S := fun h => (memOthers.mp (List.mem_filter.mp h).1).1 rfl
    have nb : b ∉ S := fun h => (memOthers.mp (List.mem_filter.mp h).1).2 rfl
    simp [n,na,nb,ab]
  have le := nd.length_le_of_subset sub
  simp only [List.length_cons] at le
  change S.length ≤ 3
  omega

structure CoreData (M : Mat) (a b : I) : Prop where
  nr : (others a b).Nodup
  nc : (common M a b).Nodup
  lr : (others a b).length = 13
  lc : (common M a b).length = 9
  cols : ∀ j ∈ common M a b, 7 ≤ col M (others a b) j ∧ col M (others a b) j ≤ 9
  massMin : 63 ≤ total (others a b) (row M (common M a b))
  rows : ∀ x ∈ others a b, 3 ≤ row M (common M a b) x ∧ row M (common M a b) x ≤ 6
  pairs : PairBound M (others a b) (common M a b)
  saturated : ∀ x ∈ others a b, row M (common M a b) x = 6 →
    (∀ y ∈ others a b, x ≠ y → meet M (common M a b) x y = 3) ∧
    (∀ j ∈ common M a b, M x j = true → col M (others a b) j = 7)
  triples : row M allLines a = 11 →
    ∀ i ∈ common M a b, ∀ j ∈ common M a b, ∀ k ∈ common M a b,
    i ≠ j → i ≠ k → j ≠ k →
    ((others a b).filter fun x => M x i && M x j && M x k).length ≤ 3

theorem project_core (h : Regular M 11 11) (ab : a ≠ b) (len : (common M a b).length = 9) :
    CoreData M a b := by
  refine ⟨nodupOthers a b,List.filter_sublist.nodup nodupAll,lengthOthers ab,len,?_,?_,?_,
    pair_residual h.1.1 ab,?_,K_three h ab⟩
  · intro j hj
    have eq := K_fullCol M ab j hj
    have cap := h.2.2.2.2 j
    exact ⟨seven h.2.1.2 ab j,by omega⟩
  · rw [mass]
    have le := upper (s := common M a b) (f := fun _ => 7) (g := col M (others a b))
      (fun j _ => seven h.2.1.2 ab j)
    rw [tot_const,len] at le
    exact le
  · intro x hx
    obtain ⟨xa,xb⟩ := memOthers.mp hx
    refine ⟨K_minRow M a b x len (h.2.1.1 x),?_⟩
    rw [count_bit]
    exact triple_at_most_six M h.1.1 h.2.1.2 a b x ab xa xb
  · intro x hx eq
    obtain ⟨xa,xb⟩ := memOthers.mp hx
    rw [count_bit] at eq
    obtain ⟨sat,low⟩ := triple_equality M h.1.1 h.2.1.2 a b x ab xa xb eq
    constructor
    · intro y hy xy
      rw [← filter_row]
      exact sat y ((List.mem_erase_of_ne (Ne.symm xy)).mpr hy)
    · intro j hj xj
      have l := low j (List.mem_filter.mpr ⟨hj,xj⟩)
      have e := K_fullCol M ab j hj
      omega


/-- Two weight-six rows must cover the nine common columns. -/
theorem six_cover (c : CoreData M a b) {x y : I}
    (hx : x ∈ others a b) (hy : y ∈ others a b) (xy : x ≠ y)
    (sx : row M (common M a b) x = 6) (sy : row M (common M a b) y = 6)
    (j : I) (hj : j ∈ common M a b) : M x j = true ∨ M y j = true := by
  apply Classical.byContradiction
  intro neither
  have mx : bit M x j = 0 := by simp [bit,show ¬ M x j = true from fun hj => neither (.inl hj)]
  have my : bit M y j = 0 := by simp [bit,show ¬ M y j = true from fun hj => neither (.inr hj)]
  have le := upper (s := (common M a b).erase j)
    (f := fun i => bit M x i + bit M y i)
    (g := fun i => 1 + bit M x i * bit M y i) (by
      intro i _
      cases h1 : M x i <;> cases h2 : M y i <;> simp [bit,h1,h2])
  have cap := c.pairs x hx y hy xy
  rw [tot_add,tot_add,tot_const,List.length_erase_of_mem hj,c.lc] at le
  unfold row at sx sy
  unfold meet at cap
  rw [peel hj,mx] at sx
  rw [peel hj,my] at sy
  rw [peel hj,mx,Nat.zero_mul] at cap
  omega

theorem two_six_mass (c : CoreData M a b) {x y : I}
    (hx : x ∈ others a b) (hy : y ∈ others a b) (xy : x ≠ y)
    (sx : row M (common M a b) x = 6) (sy : row M (common M a b) y = 6) :
    total (others a b) (row M (common M a b)) = 63 := by
  have e := congr_total (L := common M a b)
    (f := col M (others a b)) (g := fun _ => 7) (by
      intro j hj
      rcases six_cover c hx hy xy sx sy j hj with e|e
      · exact (c.saturated x hx sx).2 j hj e
      · exact (c.saturated y hy sy).2 j hj e)
  rw [mass,e,tot_const,c.lc]

/-- The maximum internal mass forces a unique six, and twelve fives. -/
theorem six_fives (c : CoreData M a b)
    (mass66 : 66 ≤ total (others a b) (row M (common M a b))) :
    total (others a b) (row M (common M a b)) = 66 ∧
    ∃ x ∈ others a b, row M (common M a b) x = 6 ∧
      ∀ y ∈ others a b, x ≠ y → row M (common M a b) y = 5 := by
  have ex : ∃ x ∈ others a b, row M (common M a b) x = 6 := by
    apply Classical.byContradiction
    intro none
    have le := upper (s := others a b)
      (f := row M (common M a b)) (g := fun _ => 5) (by
        intro x hx
        have ne : row M (common M a b) x ≠ 6 := fun e => none ⟨x,hx,e⟩
        have cap := (c.rows x hx).2
        omega)
    rw [tot_const,c.lr] at le
    omega
  obtain ⟨x,hx,sx⟩ := ex
  have other : ∀ y ∈ (others a b).erase x, row M (common M a b) y ≤ 5 := by
    intro y hy
    obtain ⟨yx,mem⟩ := c.nr.mem_erase_iff.mp hy
    have cap := (c.rows y mem).2
    apply Nat.le_of_not_gt
    intro big
    have eq := two_six_mass c hx mem yx.symm sx (by omega)
    omega
  have cap := upper (s := (others a b).erase x)
    (f := row M (common M a b)) (g := fun _ => 5) other
  rw [tot_const,List.length_erase_of_mem hx,c.lr] at cap
  have eq := peel hx (row M (common M a b))
  refine ⟨by omega,x,hx,sx,?_⟩
  intro y hy xy
  have mem := (List.mem_erase_of_ne xy.symm).mpr hy
  have cap' := upper (s := ((others a b).erase x).erase y)
    (f := row M (common M a b)) (g := fun _ => 5)
    (fun i hi => other i (List.mem_of_mem_erase hi))
  rw [tot_const,List.length_erase_of_mem mem,List.length_erase_of_mem hx,c.lr] at cap'
  have y5 := other y mem
  rw [peel mem] at eq
  omega

theorem core_mass_le (c : CoreData M a b) :
    total (others a b) (row M (common M a b)) ≤ 66 := by
  by_cases e : 66 ≤ total (others a b) (row M (common M a b))
  · exact Nat.le_of_eq (six_fives c e).1
  · omega

/-- All the global low columns are internal, and exactly these are used
by the distinguished weight-six row. The three remaining columns have
degree ten in the full matrix. -/
theorem project_rigid (h : Regular M 11 11) (ab : a ≠ b)
    (len : (common M a b).length = 9)
    (mass66 : 66 ≤ total (others a b) (row M (common M a b)))
    (l : (allLines.filter fun j => col M allLines j == 9).length ≤ 6) :
    ∃ x ∈ others a b, row M (common M a b) x = 6 ∧
      (∀ y ∈ others a b, x ≠ y → row M (common M a b) y = 5) ∧
      (∀ j, M x j = true ∧ j ∈ common M a b ↔ col M allLines j = 9) ∧
      (∀ j ∈ common M a b, M x j = false → col M allLines j = 10) := by
  have c := project_core h ab len
  obtain ⟨sum,x,hx,sx,ys⟩ := six_fives c mass66
  let S := (common M a b).filter (M x)
  let L := allLines.filter fun j => col M allLines j == 9
  have ns : S.Nodup := List.filter_sublist.nodup c.nc
  have ls : S.length = 6 := (count_bit M (common M a b) x).symm.trans sx
  have split (j : I) : j ∈ L ↔ col M allLines j = 9 := by
    simp [L,memAll]
  have sub : S ⊆ L := by
    intro j hj
    obtain ⟨i,m⟩ := List.mem_filter.mp hj
    have lo := (c.saturated x hx sx).2 j i m
    have eq := K_fullCol M ab j i
    exact (split j).mpr (by omega)
  have also : L ⊆ S := by
    intro j hj
    apply Classical.byContradiction
    intro no
    have n : (j::S).Nodup := List.nodup_cons.mpr ⟨no,ns⟩
    have le := n.length_le_of_subset (l₂ := L) (by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact hj
      · exact sub m)
    rw [List.length_cons,ls] at le
    change L.length ≤ 6 at l
    omega
  have iff9 : ∀ j, M x j = true ∧ j ∈ common M a b ↔ col M allLines j = 9 := by
    intro j
    rw [← split]
    exact ⟨fun h => sub (List.mem_filter.mpr ⟨h.2,h.1⟩),fun h =>
      ⟨(List.mem_filter.mp (also h)).2,(List.mem_filter.mp (also h)).1⟩⟩
  refine ⟨x,hx,sx,ys,iff9,?_⟩
  have lower : ∀ j ∈ common M a b, 8 ≤ col M (others a b) j + bit M x j := by
    intro j hj
    have lo := (c.cols j hj).1
    have e := K_fullCol M ab j hj
    cases m : M x j with
    | true => simp only [bit,m,↓reduceIte]; omega
    | false =>
      have ne : col M allLines j ≠ 9 := fun l => Bool.noConfusion (m.symm.trans ((iff9 j).mpr l).1)
      omega
  intro j hj zero
  have bound := upper (s := (common M a b).erase j) (f := fun _ => 8)
    (g := fun i => col M (others a b) i + bit M x i)
    (fun i hi => lower i (List.mem_of_mem_erase hi))
  rw [tot_const,List.length_erase_of_mem hj,len,tot_add] at bound
  rw [mass,peel hj] at sum
  unfold row at sx
  rw [peel hj] at sx
  have e := K_fullCol M ab j hj
  have low := lower j hj
  have z : bit M x j = 0 := by simp [bit,zero]
  omega

end Nine
#print axioms Nine.project_core
#print axioms Nine.core_mass_le
#print axioms Nine.project_rigid
