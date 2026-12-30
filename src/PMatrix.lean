module
public import PCanon
public import PInside
public import Middle9
@[expose] public section


/-!
If the remaining degree class is inhabited, one orientation has twelve
occupied columns of a pivot row with residual mass at least 101.
Normalize by row and column permutations of this particular rectangle.
The returned indices keep the connection to the original matrix, so
constraints involving the three omitted columns can subsequently be used.
-/
namespace Ten
open Z15 Deletion EncodeTail
variable {M : Mat} {a : I} {R C : List I}

theorem Pivot.perm {U V : List I} (h : Pivot M a R C)
    (pr : U.Perm R) (pc' : V.Perm C) : Pivot M a U V := by
  have wt (i : I) : row M V i = row M C i := (pc'.map (bit M i)).sum_nat
  refine ⟨h.reg,pr.trans h.pr,pc'.symm.nodup h.nc,pc'.length_eq.trans h.lc,
    fun j hj => h.occ _ (pc'.mem_iff.mp hj),?_⟩
  rw [congr_total (g:=row M C) (fun i _ => wt i)]
  exact Nat.le_trans h.heavy (Nat.le_of_eq (pr.map _).sum_nat.symm)

theorem normalize (p : Pivot M a R C) :
    ∃ U V : List I, U.Perm R ∧ V.Perm C ∧ Pivot M a U V ∧
      Valid (encode M U V) ∧ Optimal (encode M U V) ∧ Sorted (encode M U V) := by
  let F := fun W : List Nat => ∃ U V : List I, U.Perm R ∧ V.Perm C ∧ encode M U V = W
  have step : ∃ W, F W ∧ W.length = 14 :=
    ⟨_,⟨R,C,.refl _,.refl _,rfl⟩, by rw [encode,List.length_map,p.lr]⟩
  obtain ⟨W,⟨U,V,pr,pv,rfl⟩,lw,mn⟩ := choose_list_min 14 F step
  have b := p.perm pr pv
  have val := valid_of_pivot b
  have o : Optimal (encode M U V) := by
    intro X Q px pq
    obtain ⟨R',C',pr',pc',e⟩ := rotate_encode M U V X Q b.lc px pq
    exact mn _ ⟨R',C',pr'.trans pr,pc'.trans pv,e⟩ (by rw [List.length_map,px.length_eq,lw])
  exact ⟨U,V,pr,pv,b,val,o,o.sorted val.bd⟩

theorem select (h : Regular M 12 13) (d : Middle.Dense M) :
    ∃ a R C, Pivot M a R C ∧ Valid (encode M R C) ∧ Optimal (encode M R C) ∧
      Sorted (encode M R C) := by
  obtain ⟨a,C,nc,lc,occ,heavy⟩ := d
  have p : Pivot M a (Nine.rest a) C := ⟨h,.refl _,nc,lc,occ,heavy⟩
  obtain ⟨U,V,_,_,b,val,o,s⟩ := normalize p
  exact ⟨a,U,V,b,val,o,s⟩

theorem close (reject : ∀ {M : Mat} {a : I} {R C : List I}, Pivot M a R C →
    Valid (encode M R C) → Optimal (encode M R C) → Sorted (encode M R C) → False) :
    ¬ ∃ M, Regular M 12 13 ∧ Middle.Dense M := by
  rintro ⟨M,h,d⟩
  obtain ⟨_,_,_,p,v,o,s⟩ := select h d
  exact reject p v o s

end Ten
#print axioms Ten.select
#print axioms Ten.close
