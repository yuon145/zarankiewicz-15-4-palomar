module
public import LeapsInBounds.Proofs.Z14129.Merged
public import Std14
@[expose] public section


/- The upstream mask theorem is due to Moshe Barak and collaborators.
The Std-only conversion proves the exact list statement used in Split. -/
theorem Ten.order14 : Deletion.Bound 14 129 :=
  Std14.upper_14_4_129_of_mask Hs88.upper129_mask
#check @Hs88.upper129_mask
#print axioms Hs88.upper129_mask
#print axioms Ten.order14
