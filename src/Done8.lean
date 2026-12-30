module
public import AllJoin8
public import Bitmap8
@[expose] public section


namespace EightB

theorem end_valid (mapOk : ∀ W ∈ finalists, EndOK W (cost W - 50)) :
    ∀ S ∈ finals, DoneAt S :=
  Tail.joined ok7_iff mapOk

end EightB
#print axioms EightB.end_valid
