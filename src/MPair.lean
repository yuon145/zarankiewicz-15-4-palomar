module
public import NineBase
@[expose] public section


namespace Middle
open Z15 Deletion

/-- A column through x uses two of its five distinct possible partners.
At most two columns can therefore go through x. -/
theorem no_grid (M : Mat) (X Y : List I) (nx : X.Nodup) (ny : Y.Nodup)
    (lx : X.length = 6) (ly : Y.length = 6) (wt : ∀ j ∈ Y, col M X j = 3)
    (pair : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → meet M Y a b ≤ 1) : False := by
  have _ := ny  -- Distinct columns are unnecessary once pair is assumed.
  have cap (x : I) (hx : x ∈ X) : row M Y x ≤ 2 := by
    have u := upper (s := X.erase x) (f := meet M Y x) (g := fun _ => 1)
      (fun y hy => pair x hx y (List.mem_of_mem_erase hy) (nx.mem_erase_iff.mp hy).1.symm)
    rw [tot_const,List.length_erase_of_mem hx,lx] at u
    have e : total X (meet M Y x) = total Y (fun j => bit M x j * col M X j) := by
      unfold meet
      rw [exchange X Y (fun y j => bit M x j * bit M y j)]
      simp only [tot_mul,col]
    rw [peel hx,diag,congr_total (L := Y) (g := fun j => 3 * bit M x j)
      (fun j hj => by rw [wt j hj,Nat.mul_comm]),tot_mul] at e
    unfold row at *
    omega
  have h := upper (s := X) (f := row M Y) (g := fun _ => 2) cap
  rw [mass,congr_total wt,tot_const,tot_const,lx,ly] at h
  omega

end Middle
#print axioms Middle.no_grid
