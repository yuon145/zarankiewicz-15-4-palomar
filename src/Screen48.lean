module
public import Raw48
public import Lists48
public import ScreenPart48_0000
public import ScreenPart48_0001
public import ScreenPart48_0002
public import ScreenPart48_0003
public import ScreenPart48_0004
public import ScreenPart48_0005
public import ScreenPart48_0006
public import ScreenPart48_0007
public import ScreenPart48_0008
public import ScreenPart48_0009
public import ScreenPart48_0010
public import ScreenPart48_0011
public import ScreenPart48_0012
public import ScreenPart48_0013
public import ScreenPart48_0014
public import ScreenPart48_0015
public import ScreenPart48_0016
public import ScreenPart48_0017
public import ScreenPart48_0018
public import ScreenPart48_0019
public import ScreenPart48_0020
public import ScreenPart48_0021
public import ScreenPart48_0022
public import ScreenPart48_0023
public import ScreenPart48_0024
public import ScreenPart48_0025
public import ScreenPart48_0026
public import ScreenPart48_0027
public import ScreenPart48_0028
public import ScreenPart48_0029
public import ScreenPart48_0030
public import ScreenPart48_0031
public import ScreenPart48_0032
public import ScreenPart48_0033
public import ScreenPart48_0034
public import ScreenPart48_0035
public import ScreenPart48_0036
public import ScreenPart48_0037
public import ScreenPart48_0038
public import ScreenPart48_0039
public import ScreenPart48_0040
public import ScreenPart48_0041
public import ScreenPart48_0042
public import ScreenPart48_0043
public import ScreenPart48_0044
public import ScreenPart48_0045
public import ScreenPart48_0046
public import ScreenPart48_0047
public import ScreenPart48_0048
public import ScreenPart48_0049
public import ScreenPart48_0050
public import ScreenPart48_0051
public import ScreenPart48_0052
public import ScreenPart48_0053
public import ScreenPart48_0054
public import ScreenPart48_0055
public import ScreenPart48_0056
public import ScreenPart48_0057
public import ScreenPart48_0058
public import ScreenPart48_0059
public import ScreenPart48_0060
public import ScreenPart48_0061
public import ScreenPart48_0062
public import ScreenPart48_0063
public import ScreenPart48_0064
public import ScreenPart48_0065
public import ScreenPart48_0066
public import ScreenPart48_0067
public import ScreenPart48_0068
public import ScreenPart48_0069
public import ScreenPart48_0070
public import ScreenPart48_0071
public import ScreenPart48_0072
public import ScreenPart48_0073
public import ScreenPart48_0074
public import ScreenPart48_0075
public import ScreenPart48_0076
public import ScreenPart48_0077
public import ScreenPart48_0078
public import ScreenPart48_0079
public import ScreenPart48_0080
public import ScreenPart48_0081
public import ScreenPart48_0082
public import ScreenPart48_0083
public import ScreenPart48_0084
public import ScreenPart48_0085
public import ScreenPart48_0086
public import ScreenPart48_0087
public import ScreenPart48_0088
public import ScreenPart48_0089
public import ScreenPart48_0090
public import ScreenPart48_0091
public import ScreenPart48_0092
public import ScreenPart48_0093
public import ScreenPart48_0094
public import ScreenPart48_0095
public import ScreenPart48_0096
public import ScreenPart48_0097
public import ScreenPart48_0098
public import ScreenPart48_0099
public import ScreenPart48_0100
public import ScreenPart48_0101
public import ScreenPart48_0102
public import ScreenPart48_0103
public import ScreenPart48_0104
public import ScreenPart48_0105
public import ScreenPart48_0106
public import ScreenPart48_0107
public import ScreenPart48_0108
public import ScreenPart48_0109
public import ScreenPart48_0110
public import ScreenPart48_0111
public import ScreenPart48_0112
public import ScreenPart48_0113
public import ScreenPart48_0114
@[expose] public section

namespace Review75
open Phase75
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

open Phase72 Phase73 Review72 Z15Review71

noncomputable def bundles48 : List (ScreenGroup24 target48) := [
  bundle48Group0000,
  bundle48Group0001,
  bundle48Group0002,
  bundle48Group0003,
  bundle48Group0004,
  bundle48Group0005,
  bundle48Group0006,
  bundle48Group0007,
  bundle48Group0008,
  bundle48Group0009,
  bundle48Group0010,
  bundle48Group0011,
  bundle48Group0012,
  bundle48Group0013,
  bundle48Group0014,
  bundle48Group0015,
  bundle48Group0016,
  bundle48Group0017,
  bundle48Group0018,
  bundle48Group0019,
  bundle48Group0020,
  bundle48Group0021,
  bundle48Group0022,
  bundle48Group0023,
  bundle48Group0024,
  bundle48Group0025,
  bundle48Group0026,
  bundle48Group0027,
  bundle48Group0028,
  bundle48Group0029,
  bundle48Group0030,
  bundle48Group0031,
  bundle48Group0032,
  bundle48Group0033,
  bundle48Group0034,
  bundle48Group0035,
  bundle48Group0036,
  bundle48Group0037,
  bundle48Group0038,
  bundle48Group0039,
  bundle48Group0040,
  bundle48Group0041,
  bundle48Group0042,
  bundle48Group0043,
  bundle48Group0044,
  bundle48Group0045,
  bundle48Group0046,
  bundle48Group0047,
  bundle48Group0048,
  bundle48Group0049,
  bundle48Group0050,
  bundle48Group0051,
  bundle48Group0052,
  bundle48Group0053,
  bundle48Group0054,
  bundle48Group0055,
  bundle48Group0056,
  bundle48Group0057,
  bundle48Group0058,
  bundle48Group0059,
  bundle48Group0060,
  bundle48Group0061,
  bundle48Group0062,
  bundle48Group0063,
  bundle48Group0064,
  bundle48Group0065,
  bundle48Group0066,
  bundle48Group0067,
  bundle48Group0068,
  bundle48Group0069,
  bundle48Group0070,
  bundle48Group0071,
  bundle48Group0072,
  bundle48Group0073,
  bundle48Group0074,
  bundle48Group0075,
  bundle48Group0076,
  bundle48Group0077,
  bundle48Group0078,
  bundle48Group0079,
  bundle48Group0080,
  bundle48Group0081,
  bundle48Group0082,
  bundle48Group0083,
  bundle48Group0084,
  bundle48Group0085,
  bundle48Group0086,
  bundle48Group0087,
  bundle48Group0088,
  bundle48Group0089,
  bundle48Group0090,
  bundle48Group0091,
  bundle48Group0092,
  bundle48Group0093,
  bundle48Group0094,
  bundle48Group0095,
  bundle48Group0096,
  bundle48Group0097,
  bundle48Group0098,
  bundle48Group0099,
  bundle48Group0100,
  bundle48Group0101,
  bundle48Group0102,
  bundle48Group0103,
  bundle48Group0104,
  bundle48Group0105,
  bundle48Group0106,
  bundle48Group0107,
  bundle48Group0108,
  bundle48Group0109,
  bundle48Group0110,
  bundle48Group0111,
  bundle48Group0112,
  bundle48Group0113,
  bundle48Group0114
]

theorem table48_exact : target48.flat [] = Exterior48.least48 := by rfl

theorem screen48 (U : List Nat) (mem : U ∈ raw48) (tr : Triple U) (opt : Optimal U) :
    U ∈ Exterior48.least48 := by
  have eq : bundles48.map ScreenGroup24.inputs = raw48s := by rfl
  rw [raw48, ← eq] at mem
  rw [← table48_exact]
  exact screened24 target48 bundles48 U mem tr opt

#print axioms Review75.screen48

end
end Review75
