module
public import Rigid
@[expose] public section


/-!
Choose an unmatched low row b and an unmatched low column t. Every row
other than b meets b in at most six high columns. If no row hitting t
attained six, adding the contribution from t still leaves a capacity
14*6 = 84 for a required total of 81+9 = 90.
-/
namespace TenCount
open Z15 Deletion
variable {M : Mat}

theorem zero_at_three {s : List I} {f : I → Nat} (len : s.length = 4)
    (sum : total s f = 3) : ∃ x ∈ s, f x = 0 := by
  apply Classical.byContradiction
  intro bad
  have le := upper (s := s) (f := fun _ => 1) (g := f)
    (fun i hi => by
      have ne : f i ≠ 0 := fun e => bad ⟨i,hi,e⟩
      omega)
  rw [tot_const,len,sum] at le
  omega

theorem high_overlap_total (b : I) :
    total allLines (meet M (highCols M) b) = 10 * row M (highCols M) b := by
  unfold meet
  rw [exchange allLines (highCols M) (fun y j => bit M b j * bit M y j)]
  have eq : ∀ j ∈ highCols M, total allLines (fun y => bit M b j * bit M y j) =
      10 * bit M b j := by
    intro j hj
    rw [tot_mul]
    change bit M b j * col M allLines j = 10 * bit M b j
    rw [(mem_highCols _).mp hj, Nat.mul_comm]
  rw [sums_eq eq,tot_mul]
  rfl

theorem choose_high (h : Regular M 10 10)
    (b t : I) (hb : row M allLines b = 9) (zb : row M (lowCols M) b = 0)
    (ht : col M allLines t = 9) (zt : col M (lowRows M) t = 0) :
    ∃ a, row M allLines a = 10 ∧ M a t = true ∧
      6 ≤ row M (allLines.filter (M a)) b := by
  have hi : row M (highCols M) b = 9 := by
    have p : row M (highCols M) b + row M (lowCols M) b = row M allLines b :=
      column_partition h (bit M b)
    omega
  have hitHigh (i : I) (hit : M i t = true) : row M allLines i = 10 := by
    have lo := h.2.1.1 i
    have cap := h.2.2.2.1 i
    by_cases low : row M allLines i = 9
    · have gap : col M (lowRows M) t =
          bit M i t + col M ((lowRows M).erase i) t := peel ((mem_lowRows i).mpr low) _
      have one : bit M i t = 1 := by simp [bit,hit]
      omega
    · omega
  have miss : bit M b t = 0 := by
    have em : M b t = false := by
      cases e : M b t with
      | false => rfl
      | true => have := hitHigh b e; omega
    simp [bit,em]
  have sum := high_overlap_total (M := M) b
  rw [peel (memAll b),diag,hi] at sum
  have cs : col M allLines t = bit M b t + col M (allLines.erase b) t := peel (memAll b) _
  apply Classical.byContradiction
  intro bad
  have cap := upper (s := allLines.erase b)
    (f := fun i => meet M (highCols M) b i + bit M i t) (g := fun _ => 6)
    (fun i hm => by
      have bi := Ne.symm (nodupAll.mem_erase_iff.mp hm).1
      have bound := high_common_six h b i bi
      cases e : M i t with
      | false => simp [bit,e,bound]
      | true =>
        have le : meet M (highCols M) b i ≤ row M (allLines.filter (M i)) b := by
          rw [filter_row]
          have com : meet M allLines i b = meet M allLines b i :=
            sums_eq (fun j _ => Nat.mul_comm (bit M i j) (bit M b j))
          rw [com]
          exact filter_total_le _ _ _
        have lt : ¬6 ≤ row M (allLines.filter (M i)) b :=
          fun big => bad ⟨i,hitHigh i e,e,big⟩
        have one : bit M i t = 1 := by simp [bit,e]
        omega)
  rw [tot_add,tot_const,lenErase] at cap
  change total (allLines.erase b) (meet M (highCols M) b) + col M (allLines.erase b) t ≤
    14 * 6 at cap
  omega

theorem select_pivot (h : Regular M 10 10)
    (hr : ∀ i, row M allLines i = 10 → 3 ≤ row M (lowCols M) i)
    (hc : ∀ j, col M allLines j = 10 → 3 ≤ col M (lowRows M) j) :
    ∃ a b j, row M allLines a = 10 ∧ row M allLines b = 9 ∧
      row M (lowCols M) b = 0 ∧ col M allLines j = 9 ∧ col M (lowRows M) j = 1 ∧
      M a j = false ∧ 6 ≤ row M (allLines.filter (M a)) b := by
  obtain ⟨sum,_,cap,kh,_⟩ := rigid h hr hc
  obtain ⟨b,hb,zb⟩ := zero_at_three (lowRows_len h) sum
  rw [mass] at sum
  obtain ⟨t,ht,zt⟩ := zero_at_three (lowCols_len h) sum
  have br := (mem_lowRows b).mp hb
  have tc := (mem_lowCols t).mp ht
  obtain ⟨a,ha,at',ov⟩ := choose_high h b t br zb tc zt
  have ex : ∃ j ∈ lowCols M, M a j = false := by
    apply Classical.byContradiction
    intro bad
    have all := sums_eq (s := lowCols M) (f := bit M a) (g := fun _ => 1)
      (fun j hj => by
        cases e : M a j
        · exact False.elim (bad ⟨j,hj,e⟩)
        · simp [bit,e])
    rw [tot_const,lowCols_len h] at all
    change row M (lowCols M) a = 4 * 1 at all
    have := kh a ha
    omega
  obtain ⟨j,hj,miss⟩ := ex
  have jc := (mem_lowCols j).mp hj
  have ne : j ≠ t := by intro eq; rw [eq,at'] at miss; exact Bool.noConfusion miss
  have count := (count_transpose M).trans h.1.2
  have tr : Regular (transpose M) 10 10 :=
    ⟨⟨safe_transpose M h.1.1,count⟩,⟨h.2.1.2,h.2.1.1⟩,
     exceeds9 _ count,⟨h.2.2.2.2,h.2.2.2.1⟩⟩
  have pair := hits_low tr j t ne
  change col M allLines j + col M allLines t ≤
    17 + col M (lowRows M) j + col M (lowRows M) t at pair
  have le := cap j jc
  exact ⟨a,b,j,ha,br,zb,jc,by omega,miss,ov⟩

end TenCount
