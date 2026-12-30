module
public import Raw24
public import ScreenPart24_0000
public import ScreenPart24_0001
public import ScreenPart24_0002
public import ScreenPart24_0003
public import ScreenPart24_0004
public import ScreenPart24_0005
public import ScreenPart24_0006
public import ScreenPart24_0007
public import ScreenPart24_0008
public import ScreenPart24_0009
public import ScreenPart24_0010
public import ScreenPart24_0011
public import ScreenPart24_0012
public import ScreenPart24_0013
public import ScreenPart24_0014
public import ScreenPart24_0015
public import ScreenPart24_0016
public import ScreenPart24_0017
public import ScreenPart24_0018
public import ScreenPart24_0019
public import ScreenPart24_0020
public import ScreenPart24_0021
public import ScreenPart24_0022
public import ScreenPart24_0023
public import ScreenPart24_0024
public import ScreenPart24_0025
public import ScreenPart24_0026
public import ScreenPart24_0027
public import ScreenPart24_0028
public import ScreenPart24_0029
public import ScreenPart24_0030
public import ScreenPart24_0031
public import ScreenPart24_0032
public import ScreenPart24_0033
public import ScreenPart24_0034
public import ScreenPart24_0035
public import ScreenPart24_0036
public import ScreenPart24_0037
public import ScreenPart24_0038
public import ScreenPart24_0039
public import ScreenPart24_0040
public import ScreenPart24_0041
public import ScreenPart24_0042
public import ScreenPart24_0043
public import ScreenPart24_0044
public import ScreenPart24_0045
public import ScreenPart24_0046
public import ScreenPart24_0047
public import ScreenPart24_0048
public import ScreenPart24_0049
public import ScreenPart24_0050
public import ScreenPart24_0051
public import ScreenPart24_0052
public import ScreenPart24_0053
public import ScreenPart24_0054
public import ScreenPart24_0055
public import ScreenPart24_0056
public import ScreenPart24_0057
public import ScreenPart24_0058
public import ScreenPart24_0059
public import ScreenPart24_0060
public import ScreenPart24_0061
public import ScreenPart24_0062
public import ScreenPart24_0063
public import ScreenPart24_0064
@[expose] public section

namespace Phase75
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

open Phase72 Phase73 Review72 Z15Review71

noncomputable def bundles24 : List (ScreenGroup24 target24) := [
  bundle24Group0000,
  bundle24Group0001,
  bundle24Group0002,
  bundle24Group0003,
  bundle24Group0004,
  bundle24Group0005,
  bundle24Group0006,
  bundle24Group0007,
  bundle24Group0008,
  bundle24Group0009,
  bundle24Group0010,
  bundle24Group0011,
  bundle24Group0012,
  bundle24Group0013,
  bundle24Group0014,
  bundle24Group0015,
  bundle24Group0016,
  bundle24Group0017,
  bundle24Group0018,
  bundle24Group0019,
  bundle24Group0020,
  bundle24Group0021,
  bundle24Group0022,
  bundle24Group0023,
  bundle24Group0024,
  bundle24Group0025,
  bundle24Group0026,
  bundle24Group0027,
  bundle24Group0028,
  bundle24Group0029,
  bundle24Group0030,
  bundle24Group0031,
  bundle24Group0032,
  bundle24Group0033,
  bundle24Group0034,
  bundle24Group0035,
  bundle24Group0036,
  bundle24Group0037,
  bundle24Group0038,
  bundle24Group0039,
  bundle24Group0040,
  bundle24Group0041,
  bundle24Group0042,
  bundle24Group0043,
  bundle24Group0044,
  bundle24Group0045,
  bundle24Group0046,
  bundle24Group0047,
  bundle24Group0048,
  bundle24Group0049,
  bundle24Group0050,
  bundle24Group0051,
  bundle24Group0052,
  bundle24Group0053,
  bundle24Group0054,
  bundle24Group0055,
  bundle24Group0056,
  bundle24Group0057,
  bundle24Group0058,
  bundle24Group0059,
  bundle24Group0060,
  bundle24Group0061,
  bundle24Group0062,
  bundle24Group0063,
  bundle24Group0064
]

theorem screen24 (U : List Nat) (mem : U ∈ raw24) (tr : Triple U) (opt : Optimal U) :
    U ∈ listed24 := by
  have eq : bundles24.map ScreenGroup24.inputs = raw24s := by rfl
  rw [raw24, ← eq] at mem
  rw [← table24_exact]
  exact screened24 target24 bundles24 U mem tr opt

#print axioms Phase75.screen24

end
end Phase75
