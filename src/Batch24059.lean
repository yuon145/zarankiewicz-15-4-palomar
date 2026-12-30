module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1241 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 208, 197]
def tree24_1241 : Cert := .node [(14321,.node []),(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1241 : Common74.tested7 word24_1241 [7660, 15198, 5821, 15467, 11163, 14215, 3703, 511] 65 tree24_1241 = true := by decide +kernel

def word24_1242 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 208, 198]
def tree24_1242 : Cert := .node [(14321,.node []),(14322,.node []),(15151,.node []),(15317,.node []),(15333,.node []),(15334,.node []),(15345,.node []),(15348,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1242 : Common74.tested7 word24_1242 [15852, 7006, 5821, 15467, 11163, 14215, 3703, 511] 65 tree24_1242 = true := by decide +kernel

def word24_1243 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 208, 199]
def tree24_1243 : Cert := .node [(14321,.node []),(14322,.node []),(15151,.node []),(15317,.node []),(15333,.node []),(15334,.node []),(15345,.node []),(15348,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1243 : Common74.tested7 word24_1243 [7660, 7006, 5821, 15467, 11163, 14215, 3703, 511] 66 tree24_1243 = true := by decide +kernel

def word24_1244 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 193, 150, 228]
def tree24_1244 : Cert := .node [(12276,.node []),(14262,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16054,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1244 : Common74.tested7 word24_1244 [13804, 11102, 3773, 15467, 11163, 8071, 5751, 511] 66 tree24_1244 = true := by decide +kernel

def word24_1245 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 193, 166, 212]
def tree24_1245 : Cert := .node [(12276,.node []),(14262,.node []),(15348,.node [(15567,.node [])]),(15567,.node []),(15663,.node []),(15798,.node []),(15829,.node []),(16054,.node []),(16078,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1245 : Common74.tested7 word24_1245 [13804, 11102, 3773, 15467, 7067, 12167, 5751, 511] 66 tree24_1245 = true := by decide +kernel

def word24_1246 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 193, 180, 198]
def tree24_1246 : Cert := .node [(12276,.node []),(14262,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16054,.node []),(16078,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1246 : Common74.tested7 word24_1246 [13804, 7006, 3773, 15467, 11163, 12167, 5751, 511] 66 tree24_1246 = true := by decide +kernel

def word24_1247 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 193, 208, 166]
def tree24_1247 : Cert := .node []
theorem cert24_1247 : Common74.tested7 word24_1247 [13804, 7006, 7869, 15467, 11163, 8071, 9847, 511] 65 tree24_1247 = true := by decide +kernel

def word24_1248 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 149, 228]
def tree24_1248 : Cert := .node [(16370,.node []),(8178,.node []),(12274,.node []),(14074,.node []),(14201,.node []),(14313,.node [(16306,.node []),(16338,.node [])]),(14314,.node []),(14321,.node [(16330,.node [])]),(14322,.node []),(14324,.node [(16330,.node [])]),(14328,.node []),(15098,.node []),(15225,.node []),(15338,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15858,.node []),(16090,.node []),(16114,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16306,.node []),(16330,.node []),(16338,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1248 : Common74.tested7 word24_1248 [11756, 13150, 3773, 15467, 11163, 8071, 5751, 511] 66 tree24_1248 = true := by decide +kernel

def word24_1249 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 165, 212]
def tree24_1249 : Cert := .node [(12274,.node []),(14201,.node [(15334,.node [])]),(14310,.node [(15225,.node []),(16217,.node [])]),(14313,.node []),(14314,.node []),(14321,.node [(15151,.node [])]),(14324,.node [(16203,.node [])]),(14328,.node []),(15151,.node [(15857,.node []),(15858,.node []),(16368,.node [])]),(15225,.node []),(15334,.node [(16217,.node [])]),(15338,.node []),(15348,.node [(16203,.node [])]),(15352,.node []),(15857,.node []),(15858,.node []),(16203,.node []),(16217,.node []),(16230,.node []),(16241,.node []),(16244,.node []),(16330,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1249 : Common74.tested7 word24_1249 [11756, 13150, 3773, 15467, 7067, 12167, 5751, 511] 66 tree24_1249 = true := by decide +kernel

def word24_1250 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 180, 197]
def tree24_1250 : Cert := .node [(15098,.node []),(15225,.node []),(15348,.node []),(15352,.node []),(16090,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1250 : Common74.tested7 word24_1250 [7660, 13150, 3773, 15467, 11163, 12167, 5751, 511] 66 tree24_1250 = true := by decide +kernel

def word24_1251 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 196, 149]
def tree24_1251 : Cert := .node [(12274,.node []),(14074,.node []),(14201,.node []),(14313,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15225,.node []),(16090,.node []),(16114,.node []),(16217,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1251 : Common74.tested7 word24_1251 [7660, 13150, 3773, 15467, 7067, 16263, 9847, 511] 65 tree24_1251 = true := by decide +kernel

def word24_1252 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 196, 165]
def tree24_1252 : Cert := .node [(14201,.node []),(14313,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15225,.node []),(16217,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1252 : Common74.tested7 word24_1252 [7660, 13150, 3773, 15467, 15259, 8071, 9847, 511] 65 tree24_1252 = true := by decide +kernel

def word24_1253 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 196, 177]
def tree24_1253 : Cert := .node [(12274,.node []),(14074,.node []),(14328,.node []),(15098,.node []),(15225,.node []),(16090,.node []),(16114,.node []),(16217,.node [])]
theorem cert24_1253 : Common74.tested7 word24_1253 [7660, 13150, 11965, 15467, 7067, 8071, 9847, 511] 65 tree24_1253 = true := by decide +kernel

def word24_1254 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 196, 180]
def tree24_1254 : Cert := .node []
theorem cert24_1254 : Common74.tested7 word24_1254 [15852, 13150, 3773, 15467, 7067, 8071, 9847, 511] 65 tree24_1254 = true := by decide +kernel

def word24_1255 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 194, 196, 181]
def tree24_1255 : Cert := .node [(12274,.node []),(14074,.node []),(14201,.node []),(14313,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15225,.node []),(16090,.node []),(16114,.node []),(16217,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1255 : Common74.tested7 word24_1255 [7660, 13150, 3773, 15467, 7067, 8071, 9847, 511] 66 tree24_1255 = true := by decide +kernel

def word24_1256 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 149, 226]
def tree24_1256 : Cert := .node [(16369,.node []),(16372,.node []),(7930,.node [(15333,.node []),(15829,.node [])]),(8057,.node [(15798,.node [])]),(8169,.node []),(8177,.node []),(8180,.node []),(8184,.node []),(12273,.node []),(12276,.node []),(14321,.node []),(14322,.node [(15829,.node []),(16329,.node [])]),(14324,.node [(16329,.node [])]),(15098,.node [(15798,.node []),(15829,.node [])]),(15225,.node [(15798,.node []),(15829,.node [])]),(15317,.node []),(15333,.node [(16090,.node [])]),(15337,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15798,.node [(16217,.node [])]),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16090,.node []),(16092,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16217,.node []),(16241,.node []),(16244,.node []),(16284,.node []),(16305,.node []),(16308,.node []),(16329,.node []),(16337,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1256 : Common74.tested7 word24_1256 [11756, 7006, 9917, 15467, 11163, 8071, 5751, 511] 66 tree24_1256 = true := by decide +kernel

def word24_1257 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 150, 225]
def tree24_1257 : Cert := .node [(12265,.node [(14262,.node []),(16054,.node [])]),(12273,.node []),(12276,.node []),(14262,.node [(15337,.node [])]),(15317,.node []),(15333,.node []),(15337,.node [(16054,.node [])]),(15345,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16054,.node []),(16297,.node []),(16305,.node []),(16308,.node []),(16329,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_1257 : Common74.tested7 word24_1257 [7660, 11102, 9917, 15467, 11163, 8071, 5751, 511] 66 tree24_1257 = true := by decide +kernel

def word24_1258 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 163, 212]
def tree24_1258 : Cert := .node [(7930,.node []),(8180,.node []),(8184,.node []),(12273,.node []),(14074,.node []),(14262,.node []),(14310,.node []),(14314,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15858,.node []),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16312,.node []),(16368,.node [])]
theorem cert24_1258 : Common74.tested7 word24_1258 [11756, 11102, 5821, 15467, 7067, 12167, 5751, 511] 66 tree24_1258 = true := by decide +kernel

def word24_1259 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 165, 210]
def tree24_1259 : Cert := .node [(16369,.node []),(8057,.node []),(8169,.node []),(8177,.node []),(8180,.node []),(8184,.node []),(12273,.node []),(14321,.node []),(15225,.node []),(15317,.node []),(15333,.node []),(15337,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15858,.node []),(16113,.node []),(16217,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1259 : Common74.tested7 word24_1259 [11756, 7006, 9917, 15467, 7067, 12167, 5751, 511] 66 tree24_1259 = true := by decide +kernel

def word24_1260 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 166, 209]
def tree24_1260 : Cert := .node [(12026,.node [(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(15829,.node [])]),(12153,.node [(15798,.node [])]),(12265,.node []),(12273,.node [(15098,.node [])]),(12276,.node [(15098,.node []),(15963,.node [])]),(12280,.node []),(14262,.node [(15225,.node []),(15337,.node []),(15345,.node []),(15352,.node []),(16217,.node [])]),(15055,.node []),(15098,.node [(15317,.node []),(15798,.node []),(15829,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16340,.node [])]),(15225,.node [(15798,.node []),(15829,.node []),(16054,.node [])]),(15317,.node [(16058,.node []),(16090,.node [])]),(15333,.node [(15931,.node []),(15963,.node []),(16058,.node []),(16090,.node [])]),(15337,.node [(16054,.node [])]),(15345,.node [(15567,.node []),(15663,.node []),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16078,.node []),(16090,.node []),(16092,.node [])]),(15348,.node [(15567,.node []),(15931,.node []),(15963,.node []),(16043,.node []),(16051,.node []),(16058,.node []),(16075,.node []),(16083,.node []),(16090,.node [])]),(15352,.node [(16051,.node []),(16054,.node []),(16083,.node [])]),(15567,.node []),(15663,.node []),(15798,.node [(16217,.node [])]),(15829,.node [(15934,.node []),(16058,.node [])]),(15931,.node [(16340,.node [])]),(15934,.node [(16337,.node [])]),(15963,.node [(16308,.node [])]),(16030,.node []),(16043,.node []),(16051,.node []),(16054,.node [(16217,.node [])]),(16058,.node []),(16075,.node []),(16078,.node []),(16083,.node [(16188,.node [])]),(16090,.node []),(16092,.node []),(16185,.node []),(16188,.node []),(16217,.node []),(16284,.node []),(16297,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1260 : Common74.tested7 word24_1260 [7660, 11102, 9917, 15467, 7067, 12167, 5751, 511] 66 tree24_1260 = true := by decide +kernel

def word24_1261 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 177, 198]
def tree24_1261 : Cert := .node [(16122,.node []),(7930,.node []),(8184,.node []),(12026,.node []),(12153,.node []),(14074,.node []),(14310,.node [(15225,.node []),(16217,.node [])]),(14314,.node []),(14322,.node []),(14328,.node []),(15098,.node []),(15225,.node []),(15610,.node []),(15982,.node []),(15994,.node []),(16058,.node []),(16078,.node []),(16090,.node []),(16102,.node []),(16106,.node []),(16114,.node []),(16120,.node []),(16217,.node []),(16248,.node [])]
theorem cert24_1261 : Common74.tested7 word24_1261 [11756, 7006, 5821, 15467, 11163, 12167, 5751, 511] 66 tree24_1261 = true := by decide +kernel

def word24_1262 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 180, 195]
def tree24_1262 : Cert := .node [(12026,.node [(15829,.node [])]),(12153,.node [(15798,.node [])]),(12276,.node []),(12280,.node []),(14262,.node []),(15348,.node []),(15798,.node []),(15829,.node [(15934,.node []),(16058,.node [])]),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16185,.node []),(16188,.node []),(16284,.node []),(16308,.node []),(16312,.node []),(16340,.node [])]
theorem cert24_1262 : Common74.tested7 word24_1262 [7660, 7006, 9917, 15467, 11163, 12167, 5751, 511] 66 tree24_1262 = true := by decide +kernel

def word24_1263 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 208, 163]
def tree24_1263 : Cert := .node [(8177,.node []),(12026,.node []),(12276,.node []),(12280,.node []),(14322,.node []),(15858,.node []),(16114,.node []),(16368,.node [])]
theorem cert24_1263 : Common74.tested7 word24_1263 [7660, 7006, 14013, 15467, 11163, 8071, 9847, 511] 65 tree24_1263 = true := by decide +kernel

def word24_1264 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 208, 165]
def tree24_1264 : Cert := .node [(16369,.node [(13103,.node [])]),(8177,.node []),(12153,.node []),(12265,.node []),(12273,.node []),(12276,.node []),(12280,.node []),(14321,.node []),(15345,.node []),(15857,.node []),(15858,.node []),(16113,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1264 : Common74.tested7 word24_1264 [7660, 15198, 5821, 15467, 11163, 8071, 9847, 511] 65 tree24_1264 = true := by decide +kernel

def word24_1265 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 208, 166]
def tree24_1265 : Cert := .node [(8177,.node []),(15345,.node []),(16051,.node []),(16083,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1265 : Common74.tested7 word24_1265 [15852, 7006, 5821, 15467, 11163, 8071, 9847, 511] 65 tree24_1265 = true := by decide +kernel

def word24_1266 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 196, 208, 167]
def tree24_1266 : Cert := .node [(16369,.node []),(8177,.node []),(12026,.node [(15345,.node []),(16337,.node [])]),(12153,.node []),(12265,.node []),(12273,.node []),(12276,.node [(16083,.node [])]),(12280,.node [(16083,.node [])]),(14321,.node []),(14322,.node []),(15345,.node []),(15857,.node []),(15858,.node []),(16051,.node []),(16083,.node []),(16113,.node []),(16114,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1266 : Common74.tested7 word24_1266 [7660, 7006, 5821, 15467, 11163, 8071, 9847, 511] 66 tree24_1266 = true := by decide +kernel

def word24_1267 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 208, 165, 198]
def tree24_1267 : Cert := .node [(16369,.node []),(8177,.node [(15151,.node [])]),(12273,.node []),(12274,.node []),(14201,.node [(15334,.node [])]),(14310,.node [(15225,.node []),(16217,.node [])]),(14313,.node []),(14314,.node []),(14321,.node []),(14324,.node [(15151,.node []),(16075,.node []),(16203,.node [])]),(14328,.node [(15055,.node [])]),(15055,.node [(15857,.node []),(16241,.node []),(16368,.node [])]),(15151,.node [(15857,.node []),(15858,.node []),(16113,.node []),(16368,.node [])]),(15225,.node []),(15317,.node []),(15333,.node []),(15334,.node [(16217,.node [])]),(15337,.node []),(15338,.node []),(15345,.node []),(15348,.node [(16075,.node []),(16203,.node [])]),(15352,.node []),(15857,.node []),(15858,.node []),(16075,.node []),(16113,.node []),(16203,.node []),(16217,.node []),(16230,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1267 : Common74.tested7 word24_1267 [11756, 7006, 3773, 15467, 13211, 12167, 5751, 511] 66 tree24_1267 = true := by decide +kernel

def word24_1268 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 208, 166, 197]
def tree24_1268 : Cert := .node [(12273,.node [(15098,.node [])]),(15055,.node []),(15098,.node [(15317,.node []),(16305,.node []),(16337,.node [])]),(15225,.node []),(15317,.node [(16090,.node [])]),(15333,.node [(15963,.node []),(16090,.node [])]),(15337,.node []),(15345,.node [(16090,.node [])]),(15348,.node [(15963,.node []),(16051,.node []),(16075,.node []),(16083,.node []),(16090,.node [])]),(15352,.node [(16051,.node []),(16083,.node [])]),(15963,.node []),(16051,.node []),(16075,.node []),(16083,.node []),(16090,.node []),(16217,.node []),(16305,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1268 : Common74.tested7 word24_1268 [7660, 11102, 3773, 15467, 13211, 12167, 5751, 511] 66 tree24_1268 = true := by decide +kernel

def word24_1269 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 224, 149, 198]
def tree24_1269 : Cert := .node [(16369,.node []),(16370,.node []),(16372,.node []),(8177,.node [(16330,.node [])]),(8178,.node [(15829,.node []),(16329,.node [])]),(8180,.node [(16329,.node []),(16330,.node [])]),(12214,.node []),(12262,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(14074,.node [(15333,.node []),(15829,.node [])]),(14201,.node [(15798,.node [])]),(14313,.node []),(14314,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15317,.node []),(15333,.node []),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1269 : Common74.tested7 word24_1269 [11756, 7006, 3773, 15467, 11163, 14215, 5751, 511] 66 tree24_1269 = true := by decide +kernel

def word24_1270 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 224, 150, 197]
def tree24_1270 : Cert := .node [(8118,.node [(15337,.node [])]),(12273,.node []),(12276,.node []),(15317,.node []),(15333,.node []),(15337,.node [(15798,.node []),(16054,.node [])]),(15345,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16054,.node [(16329,.node [])]),(16305,.node []),(16308,.node []),(16329,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_1270 : Common74.tested7 word24_1270 [7660, 11102, 3773, 15467, 11163, 14215, 5751, 511] 66 tree24_1270 = true := by decide +kernel

def part24_059 : List (List Nat) := [word24_1241,word24_1242,word24_1243,word24_1244,word24_1245,word24_1246,word24_1247,word24_1248,word24_1249,word24_1250,word24_1251,word24_1252,word24_1253,word24_1254,word24_1255,word24_1256,word24_1257,word24_1258,word24_1259,word24_1260,word24_1261,word24_1262,word24_1263,word24_1264,word24_1265,word24_1266,word24_1267,word24_1268,word24_1269,word24_1270]
theorem done24_059 (U : List Nat) (h : U ∈ part24_059) : fastFinish U = false := by
  simp only [part24_059,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1241
  · exact Common74.sound _ _ _ _ cert24_1242
  · exact Common74.sound _ _ _ _ cert24_1243
  · exact Common74.sound _ _ _ _ cert24_1244
  · exact Common74.sound _ _ _ _ cert24_1245
  · exact Common74.sound _ _ _ _ cert24_1246
  · exact Common74.sound _ _ _ _ cert24_1247
  · exact Common74.sound _ _ _ _ cert24_1248
  · exact Common74.sound _ _ _ _ cert24_1249
  · exact Common74.sound _ _ _ _ cert24_1250
  · exact Common74.sound _ _ _ _ cert24_1251
  · exact Common74.sound _ _ _ _ cert24_1252
  · exact Common74.sound _ _ _ _ cert24_1253
  · exact Common74.sound _ _ _ _ cert24_1254
  · exact Common74.sound _ _ _ _ cert24_1255
  · exact Common74.sound _ _ _ _ cert24_1256
  · exact Common74.sound _ _ _ _ cert24_1257
  · exact Common74.sound _ _ _ _ cert24_1258
  · exact Common74.sound _ _ _ _ cert24_1259
  · exact Common74.sound _ _ _ _ cert24_1260
  · exact Common74.sound _ _ _ _ cert24_1261
  · exact Common74.sound _ _ _ _ cert24_1262
  · exact Common74.sound _ _ _ _ cert24_1263
  · exact Common74.sound _ _ _ _ cert24_1264
  · exact Common74.sound _ _ _ _ cert24_1265
  · exact Common74.sound _ _ _ _ cert24_1266
  · exact Common74.sound _ _ _ _ cert24_1267
  · exact Common74.sound _ _ _ _ cert24_1268
  · exact Common74.sound _ _ _ _ cert24_1269
  · exact Common74.sound _ _ _ _ cert24_1270
end Phase75
#print axioms Phase75.done24_059
