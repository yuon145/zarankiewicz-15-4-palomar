module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0316 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 140, 146, 162, 53, 105, 150]
def tree24_0316 : Cert := .node [(15799,.node []),(7607,.node [(16234,.node []),(16329,.node [])]),(8087,.node [(16360,.node [])]),(8103,.node [(15226,.node [])]),(8115,.node []),(11703,.node []),(12265,.node [(13783,.node []),(14775,.node []),(15734,.node [])]),(13751,.node [(16234,.node []),(16329,.node [])]),(13783,.node [(16234,.node []),(16329,.node []),(16353,.node []),(16360,.node [])]),(13811,.node [(16234,.node []),(16329,.node [])]),(13814,.node [(16234,.node []),(16329,.node [])]),(14322,.node []),(14775,.node [(16234,.node []),(16329,.node []),(16360,.node [])]),(15226,.node [(15543,.node []),(15783,.node []),(15829,.node [])]),(15543,.node [(16360,.node [])]),(15671,.node [(16360,.node [])]),(15703,.node [(16360,.node []),(16368,.node [])]),(15707,.node [(15860,.node []),(16368,.node [])]),(15731,.node [(16360,.node [])]),(15734,.node [(16329,.node []),(16353,.node []),(16360,.node [])]),(15767,.node [(16360,.node [])]),(15783,.node []),(15795,.node []),(15797,.node [(16218,.node []),(16234,.node [])]),(15798,.node [(16329,.node [])]),(15829,.node [(16218,.node []),(16234,.node []),(16242,.node [])]),(15857,.node [(16218,.node []),(16234,.node [])]),(15860,.node [(16218,.node []),(16234,.node [])]),(16218,.node []),(16234,.node []),(16242,.node []),(16305,.node []),(16306,.node []),(16329,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0316 : Common74.tested7 word24_0316 [10172, 6622, 5757, 11987, 5563, 9079, 12047, 6383] 66 tree24_0316 = true := by decide +kernel

def word24_0317 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 140, 146, 162, 53, 113, 142]
def tree24_0317 : Cert := .node []
theorem cert24_0317 : Common74.tested7 word24_0317 [10172, 6622, 5757, 7891, 9659, 9079, 12047, 6383] 66 tree24_0317 = true := by decide +kernel

def word24_0318 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 140, 146, 162, 53, 116, 139]
def tree24_0318 : Cert := .node []
theorem cert24_0318 : Common74.tested7 word24_0318 [6076, 6622, 9853, 7891, 9659, 9079, 12047, 6383] 66 tree24_0318 = true := by decide +kernel

def word24_0319 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 140, 146, 162, 54, 77, 177]
def tree24_0319 : Cert := .node [(4075,.node []),(8169,.node []),(11183,.node [(15829,.node []),(15857,.node []),(16368,.node [])]),(11215,.node [(15797,.node []),(15860,.node []),(16368,.node [])]),(11243,.node [(15709,.node []),(15797,.node []),(15860,.node []),(16340,.node []),(16356,.node []),(16368,.node [])]),(11246,.node [(15829,.node []),(15857,.node []),(16368,.node [])]),(11487,.node [(16356,.node []),(16360,.node [])]),(11615,.node [(15337,.node [])]),(11695,.node []),(11703,.node [(15309,.node []),(15337,.node [])]),(11727,.node [(16368,.node [])]),(11735,.node [(15277,.node []),(15340,.node []),(16360,.node [])]),(11755,.node [(16340,.node [])]),(11758,.node []),(11763,.node [(15277,.node []),(15340,.node [])]),(11766,.node [(15309,.node []),(15337,.node [])]),(12246,.node [(15337,.node []),(15849,.node [])]),(12262,.node [(15337,.node []),(15581,.node [])]),(12266,.node [(15581,.node []),(15829,.node [])]),(12274,.node [(15277,.node []),(15309,.node []),(15337,.node []),(15340,.node []),(15821,.node [])]),(15277,.node [(15829,.node []),(16114,.node []),(16354,.node []),(16368,.node [])]),(15309,.node [(15797,.node []),(16114,.node []),(16354,.node []),(16368,.node [])]),(15337,.node [(15709,.node []),(15860,.node []),(16114,.node []),(16294,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]),(15340,.node [(15857,.node []),(16114,.node []),(16354,.node []),(16368,.node [])]),(15581,.node [(16234,.node []),(16294,.node []),(16354,.node [])]),(15709,.node [(16354,.node [])]),(15789,.node [(16114,.node [])]),(15797,.node [(16234,.node [])]),(15821,.node [(16114,.node []),(16354,.node []),(16368,.node [])]),(15829,.node [(16234,.node []),(16354,.node []),(16360,.node [])]),(15849,.node [(16114,.node []),(16340,.node [])]),(15852,.node [(16114,.node [])]),(15857,.node [(16234,.node [])]),(15860,.node [(16234,.node [])]),(16114,.node []),(16234,.node []),(16294,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0319 : Common74.tested7 word24_0319 [4028, 12766, 9853, 11987, 5563, 4983, 12047, 6383] 66 tree24_0319 = true := by decide +kernel

def word24_0320 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 140, 146, 162, 54, 105, 149]
def tree24_0320 : Cert := .node [(4075,.node []),(7607,.node [(16234,.node []),(16329,.node [])]),(7639,.node [(16234,.node []),(16360,.node [])]),(7667,.node [(16234,.node [])]),(7670,.node [(16234,.node []),(16329,.node [])]),(8087,.node []),(8103,.node []),(8115,.node []),(8135,.node []),(8150,.node []),(8163,.node []),(8166,.node []),(8178,.node []),(11755,.node [(16340,.node [])]),(12265,.node []),(12266,.node [(15829,.node [])]),(15543,.node [(16360,.node [])]),(15795,.node []),(15797,.node [(16234,.node [])]),(15829,.node [(16234,.node []),(16354,.node []),(16360,.node [])]),(15843,.node [(16340,.node [])]),(15857,.node [(16102,.node []),(16234,.node [])]),(15860,.node [(16234,.node []),(16329,.node [])]),(16102,.node []),(16234,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16306,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0320 : Common74.tested7 word24_0320 [4028, 12766, 5757, 11987, 5563, 9079, 12047, 6383] 66 tree24_0320 = true := by decide +kernel

def word24_0321 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 146, 148, 162, 30, 105, 165]
def tree24_0321 : Cert := .node [(11997,.node [(15846,.node [])]),(12014,.node [(16305,.node [])]),(12265,.node [(15846,.node [])]),(12266,.node [(16053,.node [])]),(14310,.node [(16029,.node []),(16053,.node [])]),(15352,.node [(15846,.node [])]),(15846,.node [(16029,.node []),(16089,.node []),(16113,.node []),(16281,.node []),(16305,.node []),(16329,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]),(16029,.node [(16354,.node [])]),(16053,.node [(16234,.node []),(16354,.node []),(16360,.node [])]),(16085,.node [(16234,.node [])]),(16089,.node []),(16102,.node [(16281,.node []),(16305,.node [])]),(16113,.node [(16234,.node [])]),(16116,.node [(16234,.node [])]),(16234,.node []),(16281,.node []),(16305,.node []),(16329,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0321 : Common74.tested7 word24_0321 [4028, 13022, 5501, 10195, 13499, 2935, 12047, 6383] 66 tree24_0321 = true := by decide +kernel

def word24_0322 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 146, 148, 162, 46, 53, 201]
def tree24_0322 : Cert := .node [(7863,.node []),(7901,.node []),(12262,.node [(16089,.node [])]),(14313,.node [(16054,.node [])]),(15261,.node []),(15309,.node [(16054,.node []),(16306,.node [])]),(15767,.node []),(15783,.node [(16089,.node []),(16344,.node [])]),(16023,.node []),(16029,.node []),(16039,.node [(16344,.node [])]),(16054,.node [(16233,.node []),(16329,.node [])]),(16077,.node [(16306,.node [])]),(16089,.node [(16230,.node []),(16294,.node [])]),(16230,.node []),(16233,.node []),(16234,.node []),(16277,.node []),(16278,.node []),(16281,.node []),(16282,.node []),(16293,.node []),(16294,.node []),(16306,.node []),(16325,.node []),(16329,.node []),(16344,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0322 : Common74.tested7 word24_0322 [4028, 13022, 9597, 6099, 11451, 9079, 7951, 6383] 66 tree24_0322 = true := by decide +kernel

def word24_0323 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 146, 148, 162, 46, 77, 177]
def tree24_0323 : Cert := .node [(16093,.node []),(7901,.node [(16354,.node [])]),(11959,.node [(15309,.node [])]),(11997,.node []),(12262,.node [(15581,.node [])]),(14045,.node [(16234,.node []),(16294,.node [])]),(15069,.node [(16234,.node []),(16294,.node [])]),(15261,.node [(15858,.node []),(16354,.node [])]),(15309,.node [(15858,.node []),(16054,.node []),(16306,.node [])]),(15324,.node []),(15581,.node [(16234,.node []),(16294,.node []),(16354,.node [])]),(15858,.node [(16077,.node [])]),(15965,.node [(16306,.node []),(16354,.node [])]),(16023,.node []),(16029,.node [(16354,.node [])]),(16053,.node [(16234,.node [])]),(16054,.node []),(16077,.node [(16306,.node [])]),(16085,.node [(16234,.node [])]),(16089,.node [(16294,.node [])]),(16092,.node []),(16113,.node [(16234,.node [])]),(16116,.node [(16234,.node [])]),(16234,.node []),(16278,.node []),(16294,.node []),(16306,.node []),(16340,.node []),(16344,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0323 : Common74.tested7 word24_0323 [4028, 13022, 9597, 10195, 7355, 4983, 12047, 6383] 66 tree24_0323 = true := by decide +kernel

def word24_0324 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 146, 148, 162, 46, 113, 141]
def tree24_0324 : Cert := .node [(7863,.node [(14313,.node []),(16233,.node []),(16234,.node []),(16329,.node [])]),(11997,.node []),(14313,.node [(15543,.node []),(16051,.node []),(16053,.node [])]),(15261,.node [(15543,.node [])]),(15543,.node []),(15767,.node []),(15783,.node [(16344,.node [])]),(15795,.node []),(16029,.node []),(16051,.node []),(16053,.node [(16234,.node [])]),(16085,.node [(16234,.node [])]),(16089,.node []),(16113,.node [(16234,.node [])]),(16116,.node [(16233,.node []),(16234,.node [])]),(16233,.node []),(16234,.node []),(16277,.node []),(16281,.node []),(16282,.node []),(16293,.node []),(16305,.node []),(16306,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0324 : Common74.tested7 word24_0324 [4028, 13022, 5501, 6099, 11451, 9079, 12047, 6383] 66 tree24_0324 = true := by decide +kernel

def word24_0325 : List Nat := [3, 5, 24, 40, 192, 74, 81, 100, 146, 148, 162, 54, 77, 169]
def tree24_0325 : Cert := .node [(7901,.node []),(10943,.node []),(11246,.node [(15767,.node []),(16085,.node []),(16113,.node [])]),(11959,.node [(15309,.node []),(15337,.node [])]),(12014,.node [(15767,.node [])]),(15037,.node []),(15069,.node []),(15097,.node []),(15100,.node []),(15261,.node []),(15277,.node [(15858,.node []),(16023,.node []),(16085,.node [])]),(15289,.node []),(15309,.node [(15858,.node []),(16023,.node []),(16053,.node []),(16054,.node [])]),(15324,.node []),(15337,.node [(15767,.node []),(15858,.node []),(16023,.node []),(16054,.node []),(16116,.node [])]),(15340,.node [(15767,.node []),(15858,.node []),(16023,.node []),(16113,.node [])]),(15352,.node []),(15767,.node [(16108,.node [])]),(15858,.node [(16108,.node [])]),(16023,.node []),(16053,.node []),(16054,.node []),(16085,.node []),(16092,.node []),(16108,.node []),(16113,.node []),(16116,.node [])]
theorem cert24_0325 : Common74.tested7 word24_0325 [4028, 13022, 9597, 4051, 13499, 4983, 12047, 6383] 66 tree24_0325 = true := by decide +kernel

def word24_0326 : List Nat := [3, 5, 24, 40, 192, 74, 81, 146, 148, 162, 164, 30, 101, 105]
def tree24_0326 : Cert := .node [(15864,.node [(16102,.node [])]),(16102,.node [(16217,.node []),(16241,.node [])]),(16181,.node []),(16213,.node []),(16217,.node []),(16230,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_0326 : Common74.tested7 word24_0326 [4028, 13662, 8957, 6099, 13883, 2551, 3983, 14447] 66 tree24_0326 = true := by decide +kernel

def word24_0327 : List Nat := [3, 5, 24, 40, 192, 74, 81, 146, 148, 162, 164, 46, 77, 113]
def tree24_0327 : Cert := .node [(15337,.node [(16182,.node []),(16244,.node [])]),(15338,.node [(16181,.node []),(16213,.node []),(16241,.node []),(16244,.node [])]),(15610,.node []),(15737,.node []),(15801,.node []),(15802,.node []),(15849,.node [(16114,.node []),(16182,.node [])]),(15850,.node [(16181,.node [])]),(15864,.node []),(16114,.node []),(16181,.node []),(16182,.node []),(16213,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_0327 : Common74.tested7 word24_0327 [4028, 13662, 8957, 10195, 7739, 4599, 3983, 14447] 66 tree24_0327 = true := by decide +kernel

def word24_0328 : List Nat := [3, 5, 24, 40, 192, 74, 81, 146, 148, 162, 164, 54, 77, 105]
def tree24_0328 : Cert := .node []
theorem cert24_0328 : Common74.tested7 word24_0328 [4028, 13662, 8957, 4051, 13883, 4599, 3983, 14447] 66 tree24_0328 = true := by decide +kernel

def word24_0329 : List Nat := [3, 5, 24, 40, 192, 74, 84, 100, 140, 146, 162, 51, 53, 201]
def tree24_0329 : Cert := .node [(10215,.node []),(10219,.node []),(11239,.node []),(11243,.node []),(11751,.node []),(11755,.node []),(12262,.node []),(12266,.node []),(14183,.node []),(14187,.node []),(14247,.node []),(14251,.node []),(14309,.node []),(14313,.node []),(15333,.node [(16298,.node [])]),(15337,.node [(16294,.node [])]),(15845,.node [(16234,.node [])]),(15849,.node [(16230,.node [])]),(16230,.node []),(16234,.node []),(16294,.node []),(16298,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0329 : Common74.tested7 word24_0329 [2044, 12766, 11837, 7891, 9659, 9079, 7951, 6383] 66 tree24_0329 = true := by decide +kernel

def word24_0330 : List Nat := [3, 5, 24, 40, 192, 74, 84, 100, 140, 146, 162, 51, 77, 177]
def tree24_0330 : Cert := .node []
theorem cert24_0330 : Common74.tested7 word24_0330 [2044, 12766, 11837, 11987, 5563, 4983, 12047, 6383] 66 tree24_0330 = true := by decide +kernel

def word24_0331 : List Nat := [3, 5, 24, 40, 192, 74, 84, 100, 140, 146, 162, 51, 89, 165]
def tree24_0331 : Cert := .node [(6123,.node []),(6131,.node []),(6907,.node [(16294,.node []),(16356,.node [])]),(7035,.node [(16294,.node [])]),(7147,.node [(16294,.node [])]),(7155,.node [(16294,.node [])]),(7659,.node []),(7667,.node []),(8170,.node []),(8178,.node []),(11239,.node []),(12262,.node [(15097,.node [])]),(14313,.node []),(14321,.node []),(14971,.node [(16356,.node [])]),(15083,.node [(16356,.node []),(16368,.node [])]),(15097,.node [(16294,.node []),(16354,.node []),(16356,.node [])]),(15219,.node []),(15225,.node [(16294,.node [])]),(15331,.node []),(15337,.node [(16294,.node [])]),(15345,.node [(16106,.node []),(16294,.node [])]),(15849,.node [(16242,.node [])]),(15857,.node [(16106,.node [])]),(16106,.node []),(16242,.node []),(16294,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0331 : Common74.tested7 word24_0331 [2044, 12766, 7741, 11987, 9659, 4983, 12047, 6383] 66 tree24_0331 = true := by decide +kernel

def word24_0332 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 137, 162, 164, 194, 196]
def tree24_0332 : Cert := .node [(8172,.node []),(12252,.node []),(14204,.node []),(15100,.node [])]
theorem cert24_0332 : Common74.tested7 word24_0332 [15796, 11118, 5853, 15795, 15947, 13255, 3647, 511] 65 tree24_0332 = true := by decide +kernel

def word24_0333 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 137, 162, 164, 194, 204]
def tree24_0333 : Cert := .node [(16364,.node []),(8172,.node []),(12252,.node []),(12268,.node []),(14204,.node []),(14316,.node []),(15100,.node []),(15228,.node []),(15277,.node []),(15324,.node []),(15340,.node []),(15725,.node []),(15789,.node []),(15849,.node []),(15850,.node []),(15852,.node []),(16108,.node []),(16220,.node []),(16236,.node []),(16293,.node []),(16294,.node []),(16300,.node []),(16332,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0333 : Common74.tested7 word24_0333 [15796, 11118, 5853, 7603, 15947, 13255, 3647, 511] 66 tree24_0333 = true := by decide +kernel

def word24_0334 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 137, 162, 196, 224, 142]
def tree24_0334 : Cert := .node [(12028,.node [(15707,.node [])]),(12149,.node []),(12156,.node [(15595,.node [])]),(12190,.node []),(12252,.node [(15595,.node [])]),(12268,.node [(15707,.node [])]),(14197,.node [(15262,.node []),(16270,.node [])]),(15262,.node [(15989,.node [])]),(15595,.node []),(15707,.node []),(15989,.node []),(16158,.node []),(16213,.node []),(16270,.node [])]
theorem cert24_0334 : Common74.tested7 word24_0334 [15796, 7022, 5853, 7603, 15947, 11207, 9791, 511] 66 tree24_0334 = true := by decide +kernel

def word24_0335 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 161, 194, 196]
def tree24_0335 : Cert := .node [(8060,.node []),(12028,.node []),(15098,.node []),(15226,.node []),(15228,.node []),(15609,.node []),(15612,.node []),(15737,.node [])]
theorem cert24_0335 : Common74.tested7 word24_0335 [14260, 11630, 6877, 14771, 15947, 14279, 3647, 511] 65 tree24_0335 = true := by decide +kernel

def word24_0336 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 161, 194, 224]
def tree24_0336 : Cert := .node [(8060,.node []),(12022,.node []),(12149,.node []),(14202,.node []),(14204,.node []),(14314,.node []),(15990,.node []),(16182,.node []),(16188,.node []),(16242,.node []),(16244,.node []),(16354,.node [])]
theorem cert24_0336 : Common74.tested7 word24_0336 [14260, 11630, 15069, 14771, 15947, 6087, 3647, 511] 65 tree24_0336 = true := by decide +kernel

def word24_0337 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 161, 194, 228]
def tree24_0337 : Cert := .node [(16252,.node []),(8060,.node []),(12022,.node []),(12028,.node []),(12149,.node [(14298,.node []),(15098,.node []),(15322,.node [])]),(12156,.node []),(12252,.node []),(12268,.node []),(14074,.node []),(14202,.node []),(14204,.node []),(14298,.node []),(14314,.node []),(15098,.node []),(15226,.node []),(15228,.node []),(15322,.node []),(15338,.node []),(15606,.node []),(15609,.node []),(15612,.node []),(15725,.node []),(15733,.node []),(15737,.node []),(15740,.node []),(15789,.node []),(15833,.node []),(15836,.node []),(15849,.node []),(15852,.node []),(15990,.node []),(15996,.node []),(16114,.node []),(16120,.node []),(16181,.node []),(16182,.node []),(16188,.node []),(16220,.node []),(16236,.node []),(16242,.node []),(16244,.node []),(16248,.node []),(16338,.node []),(16344,.node []),(16354,.node []),(16360,.node [])]
theorem cert24_0337 : Common74.tested7 word24_0337 [14260, 11630, 6877, 14771, 15947, 6087, 3647, 511] 66 tree24_0337 = true := by decide +kernel

def word24_0338 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 161, 224, 198]
def tree24_0338 : Cert := .node [(16118,.node []),(16245,.node []),(7926,.node [(14313,.node [])]),(8053,.node [(14298,.node [])]),(12022,.node []),(12028,.node []),(12149,.node []),(12156,.node []),(12252,.node []),(12268,.node []),(14046,.node [(15733,.node [])]),(14070,.node []),(14073,.node []),(14074,.node []),(14076,.node []),(14189,.node [(15094,.node [])]),(14197,.node []),(14201,.node []),(14202,.node []),(14204,.node []),(14238,.node []),(14253,.node []),(14297,.node []),(14298,.node []),(14300,.node []),(14313,.node []),(14314,.node []),(14316,.node []),(15094,.node []),(15221,.node []),(15262,.node []),(15606,.node []),(15733,.node []),(15789,.node []),(15989,.node []),(15990,.node []),(16053,.node []),(16054,.node []),(16060,.node []),(16086,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16181,.node []),(16182,.node []),(16188,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16277,.node []),(16278,.node []),(16284,.node []),(16293,.node []),(16294,.node []),(16300,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node [])]
theorem cert24_0338 : Common74.tested7 word24_0338 [14260, 7534, 6877, 14771, 15947, 10183, 3647, 511] 66 tree24_0338 = true := by decide +kernel

def word24_0339 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 162, 196, 224]
def tree24_0339 : Cert := .node [(12154,.node []),(12266,.node []),(12268,.node []),(14073,.node []),(14076,.node []),(14297,.node []),(16108,.node [])]
theorem cert24_0339 : Common74.tested7 word24_0339 [16308, 13678, 10973, 14771, 15947, 6087, 3647, 511] 65 tree24_0339 = true := by decide +kernel

def word24_0340 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 162, 196, 225]
def tree24_0340 : Cert := .node [(12026,.node []),(12154,.node []),(12250,.node []),(12266,.node []),(12268,.node []),(14073,.node []),(14076,.node []),(14201,.node []),(14297,.node []),(14313,.node []),(15098,.node []),(15226,.node []),(15322,.node []),(15338,.node []),(15340,.node []),(15609,.node []),(15612,.node []),(15737,.node []),(15833,.node []),(15849,.node []),(16058,.node []),(16108,.node []),(16113,.node []),(16120,.node []),(16186,.node []),(16241,.node []),(16248,.node []),(16282,.node []),(16298,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node [])]
theorem cert24_0340 : Common74.tested7 word24_0340 [8116, 13678, 10973, 14771, 15947, 6087, 3647, 511] 66 tree24_0340 = true := by decide +kernel

def word24_0341 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 140, 162, 224, 197]
def tree24_0341 : Cert := .node [(16364,.node []),(8058,.node []),(8170,.node []),(8172,.node []),(12268,.node []),(14073,.node [(16294,.node [])]),(14076,.node []),(14189,.node []),(14197,.node []),(14201,.node []),(14204,.node []),(14238,.node [(16241,.node [])]),(14253,.node []),(14297,.node []),(14300,.node []),(14313,.node []),(14316,.node []),(15226,.node []),(15338,.node []),(15340,.node []),(15725,.node []),(15733,.node []),(15737,.node []),(15740,.node []),(15789,.node []),(15849,.node []),(15852,.node []),(16108,.node []),(16186,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16248,.node []),(16270,.node []),(16293,.node []),(16294,.node []),(16298,.node []),(16300,.node []),(16332,.node []),(16353,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0341 : Common74.tested7 word24_0341 [8116, 13678, 6877, 14771, 15947, 10183, 3647, 511] 66 tree24_0341 = true := by decide +kernel

def word24_0342 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 161, 194, 196, 172]
def tree24_0342 : Cert := .node [(16252,.node []),(7930,.node [(14197,.node [])]),(8058,.node []),(8060,.node []),(12156,.node []),(14070,.node []),(14076,.node []),(14197,.node []),(14204,.node []),(14300,.node []),(14316,.node []),(15098,.node []),(15226,.node []),(15228,.node []),(15606,.node []),(15609,.node []),(15612,.node []),(15725,.node []),(15733,.node []),(15737,.node []),(15740,.node []),(15990,.node []),(15996,.node []),(16114,.node []),(16120,.node []),(16181,.node []),(16182,.node []),(16188,.node []),(16220,.node []),(16236,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_0342 : Common74.tested7 word24_0342 [15284, 13678, 3805, 7603, 15947, 7111, 9791, 511] 66 tree24_0342 = true := by decide +kernel

def word24_0343 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 161, 196, 200, 166]
def tree24_0343 : Cert := .node [(11998,.node []),(12022,.node []),(12026,.node []),(12028,.node []),(12149,.node []),(12154,.node []),(12156,.node []),(12190,.node []),(12250,.node []),(12252,.node []),(12266,.node []),(12268,.node []),(16058,.node []),(16186,.node []),(16282,.node []),(16298,.node [])]
theorem cert24_0343 : Common74.tested7 word24_0343 [15284, 7534, 5853, 11699, 15947, 7111, 9791, 511] 66 tree24_0343 = true := by decide +kernel

def word24_0344 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 161, 196, 224, 142]
def tree24_0344 : Cert := .node [(11998,.node []),(12022,.node []),(12026,.node []),(12028,.node []),(12149,.node []),(12154,.node []),(12156,.node []),(12190,.node []),(12250,.node [(14197,.node [])]),(12252,.node []),(12266,.node [(14197,.node [])]),(12268,.node []),(14070,.node []),(14197,.node [(15322,.node [])]),(14238,.node []),(15070,.node []),(15094,.node []),(15097,.node []),(15098,.node []),(15100,.node []),(15262,.node []),(15321,.node []),(15322,.node []),(15324,.node []),(15989,.node []),(16053,.node []),(16060,.node []),(16113,.node []),(16116,.node []),(16213,.node []),(16277,.node []),(16284,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_0344 : Common74.tested7 word24_0344 [15284, 7534, 5853, 7603, 15947, 11207, 9791, 511] 66 tree24_0344 = true := by decide +kernel

def word24_0345 : List Nat := [3, 5, 24, 41, 50, 52, 73, 82, 84, 138, 162, 164, 196, 200]
def tree24_0345 : Cert := .node [(8154,.node []),(12250,.node []),(12266,.node []),(15833,.node []),(16282,.node []),(16344,.node [])]
theorem cert24_0345 : Common74.tested7 word24_0345 [16308, 14702, 9949, 7603, 15947, 13255, 3647, 511] 65 tree24_0345 = true := by decide +kernel

def part24_011 : List (List Nat) := [word24_0316,word24_0317,word24_0318,word24_0319,word24_0320,word24_0321,word24_0322,word24_0323,word24_0324,word24_0325,word24_0326,word24_0327,word24_0328,word24_0329,word24_0330,word24_0331,word24_0332,word24_0333,word24_0334,word24_0335,word24_0336,word24_0337,word24_0338,word24_0339,word24_0340,word24_0341,word24_0342,word24_0343,word24_0344,word24_0345]
theorem done24_011 (U : List Nat) (h : U ∈ part24_011) : fastFinish U = false := by
  simp only [part24_011,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0316
  · exact Common74.sound _ _ _ _ cert24_0317
  · exact Common74.sound _ _ _ _ cert24_0318
  · exact Common74.sound _ _ _ _ cert24_0319
  · exact Common74.sound _ _ _ _ cert24_0320
  · exact Common74.sound _ _ _ _ cert24_0321
  · exact Common74.sound _ _ _ _ cert24_0322
  · exact Common74.sound _ _ _ _ cert24_0323
  · exact Common74.sound _ _ _ _ cert24_0324
  · exact Common74.sound _ _ _ _ cert24_0325
  · exact Common74.sound _ _ _ _ cert24_0326
  · exact Common74.sound _ _ _ _ cert24_0327
  · exact Common74.sound _ _ _ _ cert24_0328
  · exact Common74.sound _ _ _ _ cert24_0329
  · exact Common74.sound _ _ _ _ cert24_0330
  · exact Common74.sound _ _ _ _ cert24_0331
  · exact Common74.sound _ _ _ _ cert24_0332
  · exact Common74.sound _ _ _ _ cert24_0333
  · exact Common74.sound _ _ _ _ cert24_0334
  · exact Common74.sound _ _ _ _ cert24_0335
  · exact Common74.sound _ _ _ _ cert24_0336
  · exact Common74.sound _ _ _ _ cert24_0337
  · exact Common74.sound _ _ _ _ cert24_0338
  · exact Common74.sound _ _ _ _ cert24_0339
  · exact Common74.sound _ _ _ _ cert24_0340
  · exact Common74.sound _ _ _ _ cert24_0341
  · exact Common74.sound _ _ _ _ cert24_0342
  · exact Common74.sound _ _ _ _ cert24_0343
  · exact Common74.sound _ _ _ _ cert24_0344
  · exact Common74.sound _ _ _ _ cert24_0345
end Phase75
#print axioms Phase75.done24_011
