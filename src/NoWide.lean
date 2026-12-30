module
public import WComplete
public import WAll
public import WSound
public import Heavy13
@[expose] public section


namespace Ten
open Z15 Deletion Nine
/-- A projection is ordered only after choosing a genuine pivot and
eleven occupied columns. The discarded columns are still in M. -/
theorem no_heavy {M : Mat} (h : Regular M 12 13) : ¬ PairTen.Heavy M := by
  rintro ⟨a,C,n,l,o,t⟩
  obtain ⟨R,V,pr,pv,v,opt,s⟩ := Nine.Wide.select h C n l o t
  obtain ⟨i,b,e⟩ := Nine.Wide.Walks.coverage _ v opt s
  obtain ⟨p,ok⟩ := Nine.Wide.Leaves.complete i (Nat.zero_le _) b
  rw [← e] at ok
  exact Nine.Wide.reject h pr (pv.symm.nodup n) (pv.length_eq.trans l)
    (fun j hj => o j (pv.mem_iff.mp hj)) p ok

theorem no_thirteen : ¬ ∃ M, Regular M 13 13 := by
  rintro ⟨M,h⟩
  have h' : Regular M 12 13 :=
    ⟨h.1,h.2.1,fun c => h.2.2.1 ⟨fun i => Nat.le_trans (c.1 i) (by decide),
      fun j => Nat.le_trans (c.2 j) (by decide)⟩,h.2.2.2⟩
  rcases Middle.max_row h with ⟨a,ha⟩|⟨a,ha⟩
  · exact no_heavy h' (PairTen.heavy13 h' a ha)
  · exact no_heavy (Middle.flip h') (PairTen.heavy13 (Middle.flip h') a ha)
end Ten
#print axioms Ten.no_heavy
#print axioms Ten.no_thirteen
