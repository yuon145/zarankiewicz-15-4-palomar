module
public import SignatureCases
public import SignatureA
@[expose] public section


namespace PairTen
open Z15 Deletion Nine

theorem Frame.conflict {M : Mat} (d : Frame M) (a : I) (ha : row M allLines a = 12) :
    False := by
  by_cases single : ∀ j, col M allLines j ≤ 11
  · obtain ⟨z,w,t,az,aw,at',zw,zt,wt,hz,hw,ht,rest⟩ := d.caseA ha single
    exact Ten.SignatureA.impossible d az aw at' ha zw zt wt hz hw ht rest
  have ex : ∃ z, col M allLines z = 12 := by
    apply Classical.byContradiction
    intro none
    apply single
    intro j
    have hi := d.cap.2 j
    have ne : col M allLines j ≠ 12 := fun e => none ⟨j,e⟩
    omega
  obtain ⟨z,hz⟩ := ex
  obtain ⟨b,w,ab,zw,az,aw,bz,lc,lr,other,low⟩ := d.caseB ha hz
  have large := Ten.SignatureB.mass82 d.reg d.cap ab az bz lr other
  exact Ten.SignatureB.no_frame d.reg.1.1 d.reg.2.1.1 d.reg.2.1.2 ab zw
    az aw bz lc lr large low

/-- Every remaining counterexample contains, in one orientation, an occupied
eleven-entry subset of a row whose columns carry at least 94 residual ones. -/
theorem heavy {M : Mat} (h : Regular M 12 13) :
    Heavy M ∨ Heavy (transpose M) := by
  apply Classical.byContradiction
  intro no
  have d := frame h (fun p => no (.inl p)) (fun p => no (.inr p))
  have twelve : Regular M 12 12 := ⟨h.1,h.2.1,h.2.2.1,d.cap⟩
  rcases Middle.max_row twelve with ⟨a,ha⟩|⟨a,ha⟩
  · exact d.conflict a ha
  · exact d.flip.conflict a ha

theorem close (reject : ∀ M, Regular M 12 13 → Heavy M → False) :
    ¬ ∃ M, Regular M 12 13 := by
  rintro ⟨M,h⟩
  rcases heavy h with p|p
  · exact reject M h p
  · exact reject (transpose M) (Middle.flip h) p

end PairTen
#print axioms PairTen.heavy
#print axioms PairTen.close
