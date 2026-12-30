module
public import Cert73
@[expose] public section


namespace Review73
open Phase72 Z15Review71

theorem maskSet_spec (L : List Nat) (m : Nat) :
    (maskSet L).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp [maskSet]
  | cons a L ih =>
    by_cases e : m = a
    · subst m; simp [maskSet,Nat.one_shiftLeft,Nat.testBit_or]
    · simp [maskSet,Nat.one_shiftLeft,Nat.testBit_or,ih,e,Ne.symm e]

theorem verify_sound (n : Nat) (P : List Nat) (pool need : Nat) (t : Cert)
    (v : verify n P pool need t = true) : checkExt n P pool need = false := by
  induction n generalizing P pool need t with
  | zero => simpa [verify, checkExt] using v
  | succ n ih =>
    cases t with
    | node ks =>
      rw [verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at v
      apply Bool.eq_false_iff.mpr
      rw [checkExt, ne_eq, anyBits_spec]
      rintro ⟨m,mem,ok⟩
      rw [v.1,maskSet_spec,List.mem_map] at mem
      obtain ⟨⟨j,t⟩,hin,rfl⟩ := mem
      exact Bool.false_ne_true ((ih _ _ _ _ (v.2 _ hin)).symm.trans ok)

theorem cert_sound (U P : List Nat) (need : Nat) (t : Cert)
    (v : certified U P need t = true) : fastFinish U = false := by
  simp only [certified, Bool.and_eq_true, beq_iff_eq] at v
  rcases v with ⟨⟨rfl,rfl⟩,h⟩
  rw [← closeTest_eq]
  exact verify_sound _ _ _ _ _ h

end Review73
#print axioms Review73.cert_sound
