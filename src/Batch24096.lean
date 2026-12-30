module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_2258 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 194, 196, 60, 165]
def tree24_2258 : Cert := .node [(7099,.node [(15860,.node [])]),(7147,.node []),(7155,.node []),(7162,.node []),(7674,.node []),(13291,.node []),(14067,.node []),(14823,.node [(15289,.node []),(15801,.node [])]),(15079,.node [(15801,.node [])]),(15091,.node []),(15289,.node [(15846,.node [])]),(15331,.node [(15801,.node [])]),(15334,.node [(15801,.node [])]),(15337,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15801,.node []),(15846,.node []),(15860,.node []),(15864,.node [])]
theorem cert24_2258 : Common74.tested7 word24_2258 [7916, 14750, 1917, 11947, 11611, 4039, 13111, 4351] 66 tree24_2258 = true := by decide +kernel

def word24_2259 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 196, 200, 53, 166]
def tree24_2259 : Cert := .node [(10171,.node []),(10174,.node []),(10206,.node []),(10219,.node []),(10227,.node []),(10230,.node []),(10234,.node []),(11963,.node []),(12011,.node []),(12019,.node []),(12026,.node []),(14202,.node []),(14265,.node []),(14268,.node []),(14291,.node []),(14300,.node [(15346,.node [])]),(14310,.node []),(14313,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15346,.node []),(15994,.node []),(16057,.node []),(16083,.node []),(16105,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16297,.node []),(16305,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_2259 : Common74.tested7 word24_2259 [12012, 7582, 2941, 13995, 11611, 4039, 13111, 4351] 66 tree24_2259 = true := by decide +kernel

def word24_2260 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 196, 200, 54, 165]
def tree24_2260 : Cert := .node [(6110,.node []),(6134,.node []),(12019,.node []),(14039,.node []),(14070,.node []),(14300,.node []),(14310,.node []),(14321,.node []),(14324,.node [(15007,.node [])]),(15007,.node [(16368,.node [])]),(16083,.node []),(16113,.node []),(16114,.node []),(16305,.node []),(16368,.node [])]
theorem cert24_2260 : Common74.tested7 word24_2260 [7916, 11678, 2941, 13995, 11611, 4039, 13111, 4351] 66 tree24_2260 = true := by decide +kernel

def word24_2261 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 77, 210]
def tree24_2261 : Cert := .node [(14285,.node []),(14300,.node []),(14309,.node []),(14322,.node [(15821,.node []),(16205,.node [])]),(14324,.node []),(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(15821,.node []),(15836,.node []),(15845,.node []),(15860,.node []),(16085,.node []),(16205,.node []),(16220,.node []),(16325,.node []),(16340,.node [])]
theorem cert24_2261 : Common74.tested7 word24_2261 [12012, 7070, 9597, 11947, 7515, 13255, 3895, 4351] 66 tree24_2261 = true := by decide +kernel

def word24_2262 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 78, 209]
def tree24_2262 : Cert := .node [(6138,.node []),(13743,.node [(15345,.node [(15966,.node [])]),(15966,.node [])]),(13758,.node [(15345,.node [])]),(13818,.node []),(14202,.node [(14767,.node [(15345,.node [(15901,.node [])])]),(15345,.node [])]),(14253,.node [(15966,.node [])]),(14268,.node []),(14313,.node []),(14328,.node []),(14767,.node [(15345,.node [])]),(15345,.node [(15550,.node []),(15789,.node []),(15790,.node []),(15804,.node []),(15966,.node [])]),(15550,.node []),(15610,.node []),(15789,.node []),(15790,.node []),(15804,.node []),(15849,.node []),(15850,.node []),(15864,.node []),(15966,.node []),(16205,.node []),(16220,.node [])]
theorem cert24_2262 : Common74.tested7 word24_2262 [7916, 11166, 9597, 11947, 7515, 13255, 3895, 4351] 66 tree24_2262 = true := by decide +kernel

def word24_2263 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 83, 204]
def tree24_2263 : Cert := .node [(14330,.node []),(6138,.node []),(10219,.node [(15606,.node []),(15860,.node [])]),(10234,.node [(15606,.node [])]),(13306,.node []),(13758,.node [(15345,.node [])]),(13790,.node [(15345,.node [])]),(13814,.node []),(13818,.node []),(14074,.node []),(14202,.node []),(14266,.node []),(14298,.node []),(14314,.node [(15860,.node [])]),(14322,.node [(15966,.node [])]),(14328,.node [(15846,.node [])]),(15345,.node [(15550,.node []),(15582,.node []),(15790,.node []),(15822,.node []),(15846,.node []),(15850,.node []),(15966,.node [])]),(15550,.node []),(15582,.node []),(15606,.node []),(15610,.node []),(15790,.node []),(15804,.node []),(15822,.node []),(15836,.node []),(15846,.node []),(15850,.node []),(15860,.node []),(15864,.node []),(15966,.node []),(16220,.node [])]
theorem cert24_2263 : Common74.tested7 word24_2263 [12012, 11166, 5501, 7851, 11611, 13255, 3895, 4351] 66 tree24_2263 = true := by decide +kernel

def word24_2264 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 86, 201]
def tree24_2264 : Cert := .node [(14322,.node []),(15966,.node [])]
theorem cert24_2264 : Common74.tested7 word24_2264 [7916, 11166, 9597, 7851, 11611, 13255, 3895, 4351] 66 tree24_2264 = true := by decide +kernel

def word24_2265 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 89, 198]
def tree24_2265 : Cert := .node [(14315,.node []),(14330,.node []),(6123,.node [(15860,.node [])]),(6138,.node []),(10219,.node []),(10234,.node []),(13243,.node [(15860,.node [])]),(13291,.node [(15860,.node [])]),(13299,.node []),(13306,.node []),(13803,.node [(15348,.node []),(16340,.node [])]),(13818,.node []),(14011,.node []),(14059,.node []),(14067,.node []),(14074,.node []),(14187,.node [(15348,.node []),(15860,.node []),(16340,.node [])]),(14202,.node []),(14251,.node []),(14253,.node []),(14266,.node []),(14283,.node [(15860,.node [])]),(14298,.node []),(14307,.node []),(14313,.node []),(14314,.node []),(14322,.node []),(14324,.node [(14827,.node []),(15211,.node [])]),(14328,.node []),(14827,.node [(16340,.node [])]),(15091,.node []),(15211,.node [(15860,.node []),(16340,.node [])]),(15331,.node []),(15345,.node []),(15348,.node []),(15860,.node []),(16340,.node [])]
theorem cert24_2265 : Common74.tested7 word24_2265 [12012, 7070, 5501, 11947, 11611, 13255, 3895, 4351] 66 tree24_2265 = true := by decide +kernel

def word24_2266 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 193, 30]
def tree24_2266 : Cert := .node [(10219,.node []),(10234,.node [])]
theorem cert24_2266 : Common74.tested7 word24_2266 [12012, 7070, 5501, 7851, 7515, 13255, 12087, 8447] 65 tree24_2266 = true := by decide +kernel

def word24_2267 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 193, 78]
def tree24_2267 : Cert := .node [(10234,.node [])]
theorem cert24_2267 : Common74.tested7 word24_2267 [12012, 7070, 5501, 7851, 15707, 13255, 3895, 8447] 65 tree24_2267 = true := by decide +kernel

def word24_2268 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 193, 86]
def tree24_2268 : Cert := .node []
theorem cert24_2268 : Common74.tested7 word24_2268 [12012, 7070, 5501, 16043, 7515, 13255, 3895, 8447] 65 tree24_2268 = true := by decide +kernel

def word24_2269 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 193, 94]
def tree24_2269 : Cert := .node [(10219,.node []),(10234,.node [])]
theorem cert24_2269 : Common74.tested7 word24_2269 [12012, 7070, 5501, 7851, 7515, 13255, 3895, 8447] 66 tree24_2269 = true := by decide +kernel

def word24_2270 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 200, 83]
def tree24_2270 : Cert := .node [(10234,.node []),(13814,.node []),(14322,.node []),(15550,.node []),(15606,.node []),(15790,.node []),(15846,.node []),(15860,.node [])]
theorem cert24_2270 : Common74.tested7 word24_2270 [7916, 7070, 13693, 11947, 7515, 13255, 3895, 8447] 65 tree24_2270 = true := by decide +kernel

def word24_2271 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 200, 86]
def tree24_2271 : Cert := .node [(14322,.node [])]
theorem cert24_2271 : Common74.tested7 word24_2271 [16108, 7070, 5501, 11947, 7515, 13255, 3895, 8447] 65 tree24_2271 = true := by decide +kernel

def word24_2272 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 164, 200, 87]
def tree24_2272 : Cert := .node [(10234,.node []),(13814,.node []),(14322,.node [(15789,.node [])]),(15550,.node []),(15606,.node []),(15789,.node []),(15790,.node []),(15846,.node []),(15860,.node [])]
theorem cert24_2272 : Common74.tested7 word24_2272 [7916, 7070, 5501, 11947, 7515, 13255, 3895, 8447] 66 tree24_2272 = true := by decide +kernel

def word24_2273 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 193, 30, 228]
def tree24_2273 : Cert := .node [(6123,.node [(11766,.node []),(15734,.node []),(15798,.node [])]),(6138,.node []),(11766,.node [(14187,.node [])]),(12276,.node []),(13299,.node [(16244,.node [])]),(13758,.node []),(13803,.node [(15734,.node []),(15990,.node []),(16242,.node []),(16244,.node [])]),(13818,.node []),(14067,.node []),(14187,.node [(15734,.node []),(15798,.node []),(15858,.node [])]),(14202,.node []),(14307,.node [(15734,.node [])]),(14322,.node []),(15603,.node []),(15734,.node []),(15798,.node []),(15858,.node []),(15987,.node []),(15990,.node []),(16113,.node []),(16242,.node []),(16244,.node []),(16293,.node []),(16308,.node []),(16368,.node [])]
theorem cert24_2273 : Common74.tested7 word24_2273 [14060, 11166, 3453, 11947, 11611, 7111, 5943, 4351] 66 tree24_2273 = true := by decide +kernel

def word24_2274 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 193, 54, 204]
def tree24_2274 : Cert := .node [(7670,.node [(10219,.node []),(14283,.node [])]),(10219,.node [(15606,.node []),(15860,.node [])]),(10234,.node [(15575,.node []),(15606,.node []),(15959,.node [])]),(13775,.node []),(13790,.node []),(13814,.node []),(14283,.node [(15606,.node []),(15860,.node [])]),(14298,.node [(15575,.node []),(15606,.node [])]),(15575,.node []),(15582,.node []),(15606,.node []),(15860,.node []),(15959,.node []),(15966,.node [])]
theorem cert24_2274 : Common74.tested7 word24_2274 [14060, 11166, 3453, 7851, 11611, 11207, 5943, 4351] 66 tree24_2274 = true := by decide +kernel

def word24_2275 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 193, 60, 198]
def tree24_2275 : Cert := .node [(14315,.node []),(14330,.node []),(16372,.node []),(6123,.node [(11766,.node []),(16085,.node []),(16340,.node [])]),(6138,.node [(16085,.node [])]),(8180,.node [(14283,.node [])]),(10219,.node []),(10234,.node []),(11766,.node [(13243,.node [])]),(12276,.node []),(13243,.node [(15846,.node []),(15860,.node [])]),(13291,.node [(16244,.node [])]),(13299,.node []),(13306,.node []),(13799,.node [(15994,.node [])]),(13803,.node [(16085,.node []),(16244,.node []),(16340,.node [])]),(13818,.node [(16085,.node [])]),(14011,.node []),(14055,.node []),(14059,.node []),(14067,.node []),(14074,.node []),(14187,.node [(15348,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]),(14202,.node [(16085,.node [])]),(14251,.node []),(14266,.node []),(14283,.node [(15860,.node []),(16244,.node [])]),(14298,.node []),(14307,.node []),(14309,.node []),(14313,.node []),(14314,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15348,.node [(15994,.node [])]),(15610,.node []),(15846,.node []),(15850,.node [(16085,.node [])]),(15858,.node []),(15860,.node []),(15994,.node []),(16085,.node [(16234,.node [])]),(16101,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16234,.node []),(16242,.node []),(16244,.node []),(16293,.node []),(16308,.node []),(16340,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_2275 : Common74.tested7 word24_2275 [14060, 7070, 3453, 11947, 11611, 11207, 5943, 4351] 66 tree24_2275 = true := by decide +kernel

def word24_2276 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 193, 78, 180]
def tree24_2276 : Cert := .node [(6138,.node [(15783,.node [])]),(11766,.node []),(13743,.node [(15966,.node [])]),(13758,.node []),(13818,.node []),(14767,.node []),(15550,.node []),(15610,.node []),(15734,.node []),(15783,.node [(15966,.node [])]),(15790,.node []),(15798,.node []),(15850,.node []),(15858,.node []),(15966,.node [])]
theorem cert24_2276 : Common74.tested7 word24_2276 [14060, 11166, 3453, 11947, 7515, 7111, 10039, 4351] 66 tree24_2276 = true := by decide +kernel

def word24_2277 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 193, 86, 172]
def tree24_2277 : Cert := .node [(10219,.node []),(12276,.node []),(14187,.node []),(15934,.node []),(15959,.node []),(15966,.node []),(15975,.node []),(15987,.node []),(15990,.node []),(15994,.node []),(16113,.node []),(16234,.node []),(16244,.node []),(16293,.node []),(16308,.node []),(16368,.node [])]
theorem cert24_2277 : Common74.tested7 word24_2277 [14060, 11166, 3453, 7851, 11611, 7111, 10039, 4351] 66 tree24_2277 = true := by decide +kernel

def word24_2278 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 193, 108, 150]
def tree24_2278 : Cert := .node [(15862,.node []),(6123,.node [(11766,.node []),(15734,.node []),(15798,.node []),(15830,.node []),(16085,.node []),(16340,.node [])]),(7670,.node []),(8180,.node []),(11766,.node []),(13799,.node []),(13803,.node [(15830,.node []),(16085,.node []),(16340,.node [])]),(13814,.node []),(14838,.node []),(15348,.node []),(15575,.node []),(15591,.node []),(15603,.node []),(15606,.node []),(15734,.node []),(15783,.node []),(15798,.node []),(15830,.node []),(15846,.node []),(15850,.node [(16085,.node [])]),(15858,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]
theorem cert24_2278 : Common74.tested7 word24_2278 [14060, 7070, 3453, 11947, 7515, 11207, 10039, 4351] 66 tree24_2278 = true := by decide +kernel

def word24_2279 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 200, 53, 198]
def tree24_2279 : Cert := .node [(16370,.node []),(8178,.node [(14285,.node []),(15789,.node [])]),(10219,.node []),(10234,.node []),(11695,.node []),(11766,.node []),(11963,.node []),(12019,.node []),(12203,.node []),(12274,.node []),(14202,.node []),(14253,.node []),(14268,.node []),(14285,.node [(15858,.node []),(16242,.node [])]),(14300,.node []),(14309,.node []),(14313,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15346,.node [(15789,.node []),(16173,.node [])]),(15789,.node [(16083,.node []),(16242,.node []),(16338,.node [])]),(15846,.node []),(15858,.node [(16173,.node [])]),(15860,.node []),(16057,.node []),(16083,.node []),(16113,.node []),(16114,.node []),(16173,.node [(16338,.node [])]),(16242,.node []),(16244,.node []),(16297,.node []),(16306,.node []),(16338,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_2279 : Common74.tested7 word24_2279 [12012, 7070, 3453, 13995, 11611, 11207, 5943, 4351] 66 tree24_2279 = true := by decide +kernel

def word24_2280 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 200, 54, 197]
def tree24_2280 : Cert := .node [(7670,.node []),(13775,.node []),(13790,.node []),(13814,.node []),(14285,.node []),(14300,.node []),(15519,.node []),(15575,.node []),(15606,.node []),(15860,.node [(15903,.node [])]),(15903,.node []),(15959,.node [])]
theorem cert24_2280 : Common74.tested7 word24_2280 [7916, 11166, 3453, 13995, 11611, 11207, 5943, 4351] 66 tree24_2280 = true := by decide +kernel

def word24_2281 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 162, 200, 86, 165]
def tree24_2281 : Cert := .node [(8178,.node []),(15934,.node []),(15990,.node []),(16113,.node []),(16114,.node []),(16173,.node []),(16244,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_2281 : Common74.tested7 word24_2281 [7916, 11166, 3453, 13995, 11611, 7111, 10039, 4351] 66 tree24_2281 = true := by decide +kernel

def word24_2282 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 164, 193, 30, 226]
def tree24_2282 : Cert := .node [(12276,.node []),(13243,.node [(16244,.node [])]),(13291,.node [(15990,.node []),(16244,.node [])]),(13299,.node []),(13306,.node [(16277,.node [])]),(13803,.node [(15990,.node []),(16244,.node []),(16277,.node [])]),(14067,.node []),(14187,.node []),(14307,.node []),(14321,.node []),(15603,.node []),(15987,.node []),(15990,.node []),(16113,.node []),(16244,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16368,.node [])]
theorem cert24_2282 : Common74.tested7 word24_2282 [14060, 3998, 10621, 11947, 11611, 7111, 5943, 4351] 66 tree24_2282 = true := by decide +kernel

def word24_2283 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 164, 193, 46, 210]
def tree24_2283 : Cert := .node [(16372,.node []),(8180,.node []),(12276,.node []),(13291,.node [(15990,.node []),(16244,.node [])]),(13306,.node [(15783,.node []),(15975,.node []),(16244,.node []),(16277,.node [])]),(13743,.node [(16085,.node []),(16340,.node [])]),(13775,.node [(15990,.node []),(16113,.node []),(16308,.node []),(16368,.node [])]),(13799,.node []),(13803,.node [(15990,.node []),(16085,.node []),(16244,.node []),(16340,.node [])]),(14055,.node []),(14070,.node []),(14187,.node [(14838,.node []),(15348,.node []),(15606,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]),(14293,.node []),(14307,.node []),(14309,.node []),(14321,.node [(14767,.node [])]),(14324,.node []),(14767,.node [(16368,.node [])]),(14838,.node [(16305,.node [])]),(15277,.node []),(15348,.node []),(15591,.node []),(15606,.node [(16277,.node [])]),(15783,.node []),(15789,.node []),(15846,.node []),(15860,.node []),(15975,.node []),(15990,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16173,.node []),(16244,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16340,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_2283 : Common74.tested7 word24_2283 [14060, 3998, 10621, 11947, 7515, 11207, 5943, 4351] 66 tree24_2283 = true := by decide +kernel

def word24_2284 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 164, 193, 54, 202]
def tree24_2284 : Cert := .node [(14039,.node []),(15606,.node [])]
theorem cert24_2284 : Common74.tested7 word24_2284 [14060, 3998, 10621, 7851, 11611, 11207, 5943, 4351] 66 tree24_2284 = true := by decide +kernel

def word24_2285 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 164, 193, 78, 178]
def tree24_2285 : Cert := .node [(13243,.node []),(13306,.node [(15783,.node []),(16277,.node [])]),(13743,.node []),(14767,.node []),(15277,.node []),(15783,.node []),(15789,.node []),(16277,.node [])]
theorem cert24_2285 : Common74.tested7 word24_2285 [14060, 3998, 10621, 11947, 7515, 7111, 10039, 4351] 66 tree24_2285 = true := by decide +kernel

def word24_2286 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 164, 193, 86, 170]
def tree24_2286 : Cert := .node [(12276,.node []),(14187,.node []),(15959,.node []),(15975,.node []),(15987,.node []),(15990,.node []),(16113,.node []),(16173,.node []),(16244,.node []),(16293,.node []),(16308,.node []),(16368,.node [])]
theorem cert24_2286 : Common74.tested7 word24_2286 [14060, 3998, 10621, 7851, 11611, 7111, 10039, 4351] 66 tree24_2286 = true := by decide +kernel

def word24_2287 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 148, 164, 193, 102, 154]
def tree24_2287 : Cert := .node [(16372,.node []),(8180,.node []),(12276,.node [(15603,.node [])]),(13299,.node []),(14039,.node []),(14055,.node []),(14067,.node []),(14070,.node []),(14307,.node []),(14321,.node []),(14324,.node []),(14838,.node []),(15348,.node [(15987,.node [])]),(15575,.node [(16308,.node []),(16368,.node [])]),(15591,.node []),(15603,.node [(16244,.node []),(16340,.node [])]),(15606,.node []),(15846,.node []),(15860,.node [(15987,.node [])]),(15959,.node [(16368,.node [])]),(15975,.node []),(15987,.node [(16340,.node [])]),(15990,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16244,.node []),(16305,.node []),(16308,.node []),(16340,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_2287 : Common74.tested7 word24_2287 [14060, 3998, 10621, 7851, 7515, 11207, 10039, 4351] 66 tree24_2287 = true := by decide +kernel

def part24_096 : List (List Nat) := [word24_2258,word24_2259,word24_2260,word24_2261,word24_2262,word24_2263,word24_2264,word24_2265,word24_2266,word24_2267,word24_2268,word24_2269,word24_2270,word24_2271,word24_2272,word24_2273,word24_2274,word24_2275,word24_2276,word24_2277,word24_2278,word24_2279,word24_2280,word24_2281,word24_2282,word24_2283,word24_2284,word24_2285,word24_2286,word24_2287]
theorem done24_096 (U : List Nat) (h : U ∈ part24_096) : fastFinish U = false := by
  simp only [part24_096,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_2258
  · exact Common74.sound _ _ _ _ cert24_2259
  · exact Common74.sound _ _ _ _ cert24_2260
  · exact Common74.sound _ _ _ _ cert24_2261
  · exact Common74.sound _ _ _ _ cert24_2262
  · exact Common74.sound _ _ _ _ cert24_2263
  · exact Common74.sound _ _ _ _ cert24_2264
  · exact Common74.sound _ _ _ _ cert24_2265
  · exact Common74.sound _ _ _ _ cert24_2266
  · exact Common74.sound _ _ _ _ cert24_2267
  · exact Common74.sound _ _ _ _ cert24_2268
  · exact Common74.sound _ _ _ _ cert24_2269
  · exact Common74.sound _ _ _ _ cert24_2270
  · exact Common74.sound _ _ _ _ cert24_2271
  · exact Common74.sound _ _ _ _ cert24_2272
  · exact Common74.sound _ _ _ _ cert24_2273
  · exact Common74.sound _ _ _ _ cert24_2274
  · exact Common74.sound _ _ _ _ cert24_2275
  · exact Common74.sound _ _ _ _ cert24_2276
  · exact Common74.sound _ _ _ _ cert24_2277
  · exact Common74.sound _ _ _ _ cert24_2278
  · exact Common74.sound _ _ _ _ cert24_2279
  · exact Common74.sound _ _ _ _ cert24_2280
  · exact Common74.sound _ _ _ _ cert24_2281
  · exact Common74.sound _ _ _ _ cert24_2282
  · exact Common74.sound _ _ _ _ cert24_2283
  · exact Common74.sound _ _ _ _ cert24_2284
  · exact Common74.sound _ _ _ _ cert24_2285
  · exact Common74.sound _ _ _ _ cert24_2286
  · exact Common74.sound _ _ _ _ cert24_2287
end Phase75
#print axioms Phase75.done24_096
