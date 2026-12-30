module
public import NineBase
@[expose] public section


/-!
A row of degree twelve leaves three unused columns. The total degree of
these columns is at most twice fourteen plus the triple intersection bound.
Attaining 34 forces equality in the triple bound and in every residual row.
-/
namespace Middle
open Z15 Deletion

def Strong (M : Mat) := ∀ i, row M allLines i = 12 →
  34 ≤ total (Nine.outside M i) (col M allLines)

theorem out_three (M : Mat) (a : I) (ha : row M allLines a = 12) :
    (Nine.outside M a).length = 3 := by
  have p := Nine.partition allLines (M a) (fun _ => 1)
  rw [tot_const,tot_const,tot_const,show allLines.length = 15 from List.length_finRange] at p
  rw [count_bit] at ha
  unfold Nine.outside
  omega

theorem force_hits {M : Mat} (h : Regular M 12 12) {a z u v : I}
    (zu : z ≠ u) (zv : z ≠ v) (uv : u ≠ v)
    (hz : M a z = false) (hu : M a u = false) (hv : M a v = false)
    (s : 34 ≤ col M allLines z + (col M allLines u + col M allLines v)) :
    (tripleCols (transpose M) z u v).length = 6 ∧
    (∀ i, i ≠ a → M i z = false → M i u = true ∧ M i v = true) := by
  let p := fun i => M i v && (M i z && M i u)
  let f := fun i => bit M i z + (bit M i u + bit M i v)
  let g := fun i => 2 + (if p i then 1 else 0)
  have b (i : I) : f i ≤ g i := by
    unfold f g p bit
    cases M i z <;> cases M i u <;> cases M i v <;> decide
  have t : tripleCols (transpose M) z u v = allLines.filter p := by
    rw [tripleCols,common,List.filter_filter]
    rfl
  have cap := triple_at_most_six (transpose M) (safe_transpose M h.1.1)
    h.2.1.1 z u v zu zv.symm uv.symm
  have massf : 34 ≤ total allLines f := by
    unfold f
    rw [tot_add,tot_add]
    exact s
  have massg : total allLines g = 30 + (tripleCols (transpose M) z u v).length := by
    unfold g
    rw [tot_add,tot_const,show allLines.length = 15 from List.length_finRange,filter_count,t]
  have le := upper (s := allLines.erase a) (f := f) (g := g) (fun i _ => b i)
  have fa : f a = 0 := by simp [f,bit,hz,hu,hv]
  have ga : g a = 2 := by simp [g,p,hz]
  rw [peel (memAll a), fa] at massf
  rw [peel (memAll a), ga] at massg
  refine ⟨by omega,?_⟩
  intro i ia iz
  have m : i ∈ allLines.erase a := nodupAll.mem_erase_iff.mpr ⟨ia,memAll _⟩
  have other := upper (s := (allLines.erase a).erase i) (f := f) (g := g) (fun j _ => b j)
  rw [peel m] at massf massg
  have eq : g i ≤ f i := by omega
  cases u1 : M i u <;> cases v1 : M i v <;> simp [g,p,f,bit,iz,u1,v1] at eq ⊢

theorem two_items (L : List I) (len : L.length = 2) : ∃ u v, L = [u,v] := by
  match L,len with
  | [u,v],_ => exact ⟨u,v,rfl⟩
  | [],e => simp at e
  | [_],e => simp at e
  | _::_::_::_,e => simp at e

theorem name_tail (S : List I) (nd : S.Nodup) (length : S.length = 3)
    (z : I) (nz : z ∈ S) (f : I → Nat) (sum : 34 ≤ total S f) :
    ∃ u v, z ≠ u ∧ z ≠ v ∧ u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ 34 ≤ f z + (f u + f v) := by
  have len : (S.erase z).length = 2 := by rw [List.length_erase_of_mem nz,length]
  obtain ⟨u,v,e⟩ := two_items _ len
  obtain ⟨uz,mu⟩ := nd.mem_erase_iff.mp (show u ∈ S.erase z by rw [e];simp)
  obtain ⟨vz,mv⟩ := nd.mem_erase_iff.mp (show v ∈ S.erase z by rw [e];simp)
  have uv := nd.erase z
  rw [e] at uv
  have ne : u ≠ v := by simpa using uv
  rw [peel nz,e,tot_cons,tot_cons] at sum
  exact ⟨u,v,uz.symm,vz.symm,ne,mu,mv,sum⟩

theorem named {M : Mat} (h : Regular M 12 12) (r : Strong M)
    (a : I) (ha : row M allLines a = 12) (z : I) (hz : M a z = false) :
    ∃ u v : I, z ≠ u ∧ z ≠ v ∧ u ≠ v ∧ M a u = false ∧ M a v = false ∧
      (tripleCols (transpose M) z u v).length = 6 ∧
      (∀ i, i ≠ a → M i z = false → M i u = true ∧ M i v = true) := by
  let S := Nine.outside M a
  have nz : z ∈ S := (Nine.mem_out M a z).mpr hz
  have nd : S.Nodup := List.filter_sublist.nodup nodupAll
  obtain ⟨u,v,zu,zv,uv,mu,mv,sum⟩ := name_tail S nd (out_three M a ha) z nz _ (r a ha)
  have hu := (Nine.mem_out M a u).mp mu
  have hv := (Nine.mem_out M a v).mp mv
  exact ⟨u,v,zu,zv,uv,hu,hv,force_hits h zu zv uv hz hu hv sum⟩

theorem rigid {M : Mat} (h : Regular M 12 12) (r : Strong M) (a : I)
    (ha : row M allLines a = 12) :
    ∃ z u v : I, z ≠ u ∧ z ≠ v ∧ u ≠ v ∧ M a z = false ∧ M a u = false ∧ M a v = false ∧
      col M allLines z = 12 ∧ (tripleCols (transpose M) z u v).length = 6 ∧
      (∀ i, i ≠ a → M i z = false → M i u = true ∧ M i v = true) := by
  have hi : ∃ z ∈ Nine.outside M a, col M allLines z = 12 := by
    apply Classical.byContradiction
    intro none
    have le := upper (s := Nine.outside M a) (f := col M allLines) (g := fun _ => 11)
      (fun j hj => by
        have cap := h.2.2.2.2 j
        have ne : col M allLines j ≠ 12 := fun e => none ⟨j,hj,e⟩
        omega)
    rw [tot_const,out_three M a ha] at le
    have := r a ha
    omega
  obtain ⟨z,hz,c⟩ := hi
  have zero := (Nine.mem_out M a z).mp hz
  obtain ⟨u,v,zu,zv,uv,hu,hv,d⟩ := named h r a ha z zero
  exact ⟨z,u,v,zu,zv,uv,zero,hu,hv,c,d⟩
end Middle
#print axioms Middle.rigid
#print axioms Middle.named
