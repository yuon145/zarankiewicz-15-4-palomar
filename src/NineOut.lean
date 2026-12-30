module
public import NineCore
public import NineBase
@[expose] public section


/-!
Consider two pivot rows and two pivot columns, with all four intersections
zero. Relative to the opposite pivot pair there are nine common lines
and four other nonpivot lines per side. If all four noncommon rows had
ordinary internal weight five, the two complementary sets of four would
induce a forbidden rectangle.
-/
namespace Nine
open Z15 Deletion

theorem total_remove_pivots {a b : I} (ab : a ≠ b) (f : I → Nat) :
    total allLines f = f a + (f b + total (others a b) f) := by
  have mb := (List.mem_erase_of_ne (Ne.symm ab)).mpr (memAll b)
  rw [peel (memAll a),peel mb,others]

theorem filter_outside {a b : I} (ab : a ≠ b) (p : I → Bool)
    (pa : p a = false) (pb : p b = false) (len : (allLines.filter p).length = 9) :
    ((others a b).filter fun x => !(p x)).length = 4 := by
  have eq := total_remove_pivots ab (fun i => if p i then 1 else 0)
  simp only [pa,pb,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at eq
  rw [filter_count,filter_count,len] at eq
  have n := partition (others a b) p (fun _ => 1)
  rw [tot_const,tot_const,tot_const,lengthOthers ab] at n
  omega

theorem outside_full {M : Mat} {i z w : I} (zw : z ≠ w)
    (p : I → Bool) (pz : p z = false) (pw : p w = false)
    (len : (allLines.filter p).length = 9)
    (high : 10 ≤ row M allLines i) (ord : row M (allLines.filter p) i = 5)
    (avoid : ¬ (M i z = true ∧ M i w = true)) :
    ∀ j ∈ (others z w).filter (fun j => !(p j)), M i j = true := by
  let R := others z w
  let Q := R.filter fun j => !(p j)
  have eq := total_remove_pivots zw (bit M i)
  have hit : bit M i z + bit M i w ≤ 1 := by
    cases e : M i z <;> cases d : M i w <;> simp [bit,e,d] at * <;> contradiction
  have sub : (R.filter p) ⊆ allLines.filter p := by
    intro j hj
    exact List.mem_filter.mpr ⟨memAll _,(List.mem_filter.mp hj).2⟩
  have nd : (R.filter p).Nodup := List.filter_sublist.nodup (nodupOthers z w)
  have les : row M (R.filter p) i ≤ 5 := by
    rw [←ord,count_bit,count_bit]
    exact (List.filter_sublist.nodup nd).length_le_of_subset (by
      intro j hj
      exact List.mem_filter.mpr ⟨sub (List.mem_filter.mp hj).1,(List.mem_filter.mp hj).2⟩)
  have split := partition R p (bit M i)
  have lenq : Q.length = 4 := filter_outside zw p pz pw len
  have four : 4 ≤ total Q (bit M i) := by
    change total allLines (bit M i) = _ + (_ + total R (bit M i)) at eq
    change row M (R.filter p) i + total Q (bit M i) = total R (bit M i) at split
    unfold row at high
    omega
  intro j hj
  have cap := upper (s := Q.erase j) (f := bit M i) (g := fun _ => 1)
    (by intro k _; unfold bit; split <;> decide)
  change j ∈ Q at hj
  rw [tot_const,List.length_erase_of_mem hj,lenq] at cap
  rw [peel hj] at four
  cases e : M i j with
  | true => rfl
  | false =>
    have zero : bit M i j = 0 := by simp [bit,e]
    omega

theorem special_out {M : Mat} (h : Regular M 11 11) {a b z w x : I}
    (ab : a ≠ b) (zw : z ≠ w) (_ha : row M allLines a = 11) (_hb : row M allLines b = 11)
    (_hz : col M allLines z = 11) (_hw : col M allLines w = 11)
    (len : (common M a b).length = 9) (len' : (common (transpose M) z w).length = 9)
    (az : M a z = false) (aw : M a w = false) (bz : M b z = false) (_bw : M b w = false)
    (other : ∀ i ∈ others a b, i ∉ common (transpose M) z w → 10 ≤ row M allLines i)
    (norm : ∀ y ∈ others a b, x ≠ y → row M (common M a b) y = 5) :
    x ∉ common (transpose M) z w := by
  intro hx
  let p := fun j => M a j && M b j
  let q := fun i => M i z && M i w
  let P := (others a b).filter fun i => !(q i)
  let Q := (others z w).filter fun j => !(p j)
  have pz : p z = false := by simp [p,az]
  have pw : p w = false := by simp [p,aw]
  have qa : q a = false := by simp [q,az]
  have qb : q b = false := by simp [q,bz]
  have nP : P.Nodup := List.filter_sublist.nodup (nodupOthers a b)
  have nQ : Q.Nodup := List.filter_sublist.nodup (nodupOthers z w)
  have lP : P.length = 4 := filter_outside ab q qa qb len'
  have lQ : Q.length = 4 := filter_outside zw p pz pw len
  apply (noFour_iff_rect M).mp h.1.1
  refine ⟨P,Q,nP,nQ,lP,lQ,?_⟩
  intro i hi
  obtain ⟨hi,miss⟩ := List.mem_filter.mp hi
  have avoid : ¬ (M i z = true ∧ M i w = true) := by
    rintro ⟨e,d⟩
    simp [q,e,d] at miss
  have no : i ∉ common (transpose M) z w := by
    intro use
    exact avoid ((Bool.and_eq_true _ _).mp (List.mem_filter.mp use).2)
  have xi : x ≠ i := fun e => no (e ▸ hx)
  exact outside_full zw p pz pw len (other i hi no) (norm i hi xi) avoid

end Nine
#print axioms Nine.special_out
