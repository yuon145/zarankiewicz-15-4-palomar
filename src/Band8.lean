module
public import Phase8B
public import Weight8
@[expose] public section


namespace EightB
open Deletion Z15

theorem band_upper (M : Mat) (safe : NoFour M) (low : MinNine M) (cap : Cap M 10) :
    weight M ≤ 145 := regular_band exclude_ten M safe low cap

end EightB
#check @EightB.band_upper
#print axioms EightB.band_upper
