module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1271 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 193, 150, 212]
def tree24_1271 : Cert := .node [(12276,.node [(14031,.node [])]),(14031,.node []),(14127,.node []),(14262,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16054,.node []),(16078,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1271 : Common74.tested7 word24_1271 [13804, 11102, 3773, 15467, 3995, 15239, 5751, 511] 66 tree24_1271 = true := by decide +kernel

def word24_1272 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 193, 208, 150]
def tree24_1272 : Cert := .node [(14031,.node []),(14262,.node []),(15798,.node []),(15829,.node [])]
theorem cert24_1272 : Common74.tested7 word24_1272 [13804, 7006, 7869, 15467, 3995, 15239, 9847, 511] 65 tree24_1272 = true := by decide +kernel

def word24_1273 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 147, 212]
def tree24_1273 : Cert := .node [(7930,.node []),(8180,.node []),(8184,.node []),(14074,.node []),(14262,.node []),(14310,.node []),(14314,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15345,.node [(16030,.node [])]),(15858,.node []),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16312,.node []),(16368,.node [])]
theorem cert24_1273 : Common74.tested7 word24_1273 [11756, 11102, 5821, 15467, 3995, 15239, 5751, 511] 66 tree24_1273 = true := by decide +kernel

def word24_1274 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 149, 210]
def tree24_1274 : Cert := .node [(16357,.node []),(16372,.node []),(7930,.node [(15333,.node []),(15829,.node []),(16293,.node []),(16325,.node [])]),(8165,.node [(15098,.node []),(16090,.node [])]),(8169,.node []),(8180,.node [(11983,.node []),(15567,.node []),(16075,.node [])]),(8184,.node []),(11983,.node [(14322,.node [])]),(12261,.node []),(12276,.node []),(14309,.node [(15098,.node []),(16090,.node []),(16344,.node [])]),(14322,.node [(15829,.node []),(16077,.node []),(16269,.node []),(16325,.node []),(16329,.node [])]),(14324,.node [(16075,.node []),(16329,.node [])]),(15098,.node [(15829,.node []),(16269,.node []),(16293,.node []),(16308,.node []),(16325,.node [])]),(15225,.node [(15798,.node [])]),(15317,.node []),(15333,.node [(16090,.node [])]),(15337,.node []),(15345,.node []),(15348,.node [(16075,.node [])]),(15352,.node []),(15567,.node []),(15798,.node []),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16075,.node [(16308,.node [])]),(16077,.node []),(16090,.node [(16293,.node [])]),(16092,.node []),(16101,.node []),(16114,.node [(16269,.node [])]),(16116,.node []),(16229,.node []),(16244,.node []),(16269,.node []),(16284,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1274 : Common74.tested7 word24_1274 [11756, 7006, 9917, 15467, 3995, 15239, 5751, 511] 66 tree24_1274 = true := by decide +kernel

def word24_1275 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 150, 209]
def tree24_1275 : Cert := .node [(16079,.node []),(7887,.node [(12276,.node [])]),(11983,.node []),(12026,.node [(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16293,.node []),(16325,.node [])]),(12261,.node [(15098,.node []),(16058,.node []),(16090,.node [])]),(12265,.node [(14262,.node []),(16054,.node [])]),(12276,.node [(15098,.node []),(15567,.node []),(16043,.node []),(16075,.node [])]),(12280,.node [(16039,.node []),(16071,.node [])]),(14031,.node [(15225,.node [(15798,.node [(12018,.node [])])]),(15352,.node []),(15798,.node [])]),(14127,.node [(15098,.node [(15829,.node [])]),(15345,.node [(16090,.node [])]),(15352,.node []),(15829,.node []),(16090,.node []),(16344,.node [])]),(14262,.node [(15098,.node []),(15225,.node []),(15337,.node []),(15345,.node []),(15352,.node []),(15567,.node []),(16075,.node []),(16297,.node []),(16329,.node [])]),(15055,.node [(16312,.node [])]),(15098,.node [(15317,.node []),(15829,.node []),(16269,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16340,.node [])]),(15225,.node [(15798,.node []),(16054,.node [])]),(15317,.node [(16058,.node []),(16090,.node [])]),(15333,.node [(16058,.node []),(16090,.node [])]),(15337,.node [(16030,.node []),(16054,.node [])]),(15345,.node [(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16078,.node []),(16090,.node []),(16092,.node [])]),(15348,.node [(16043,.node []),(16058,.node []),(16075,.node []),(16090,.node [])]),(15352,.node [(16015,.node []),(16039,.node []),(16054,.node []),(16071,.node [])]),(15567,.node []),(15663,.node []),(15798,.node []),(15829,.node [(15934,.node []),(16058,.node [])]),(15919,.node []),(15934,.node []),(15951,.node []),(16015,.node []),(16030,.node []),(16039,.node [(16344,.node [])]),(16043,.node [(16340,.node [])]),(16054,.node [(16329,.node [])]),(16058,.node [(16325,.node [])]),(16071,.node [(16312,.node [])]),(16075,.node [(16308,.node [])]),(16077,.node []),(16078,.node []),(16090,.node [(16293,.node [])]),(16092,.node []),(16173,.node []),(16188,.node []),(16269,.node []),(16284,.node []),(16293,.node []),(16297,.node []),(16308,.node []),(16312,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1275 : Common74.tested7 word24_1275 [7660, 11102, 9917, 15467, 3995, 15239, 5751, 511] 66 tree24_1275 = true := by decide +kernel

def word24_1276 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 208, 147]
def tree24_1276 : Cert := .node [(12026,.node []),(12276,.node []),(12280,.node []),(14262,.node []),(14310,.node []),(14322,.node []),(14324,.node []),(15345,.node []),(15858,.node []),(16030,.node []),(16054,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16368,.node [])]
theorem cert24_1276 : Common74.tested7 word24_1276 [7660, 7006, 14013, 15467, 3995, 15239, 9847, 511] 65 tree24_1276 = true := by decide +kernel

def word24_1277 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 208, 149]
def tree24_1277 : Cert := .node [(12026,.node []),(12261,.node []),(12265,.node []),(12276,.node []),(12280,.node []),(14309,.node []),(14322,.node []),(14324,.node []),(15345,.node []),(15857,.node []),(16101,.node []),(16116,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1277 : Common74.tested7 word24_1277 [7660, 15198, 5821, 15467, 3995, 15239, 9847, 511] 65 tree24_1277 = true := by decide +kernel

def word24_1278 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 208, 150]
def tree24_1278 : Cert := .node [(11983,.node []),(14031,.node []),(14262,.node []),(15345,.node []),(16015,.node []),(16030,.node []),(16039,.node []),(16054,.node []),(16071,.node [])]
theorem cert24_1278 : Common74.tested7 word24_1278 [15852, 7006, 5821, 15467, 3995, 15239, 9847, 511] 65 tree24_1278 = true := by decide +kernel

def word24_1279 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 196, 208, 151]
def tree24_1279 : Cert := .node [(11983,.node [(12276,.node []),(14324,.node []),(16116,.node []),(16368,.node [])]),(12026,.node [(15345,.node [])]),(12261,.node [(16030,.node [])]),(12265,.node [(14262,.node []),(16054,.node [])]),(12276,.node [(14031,.node []),(16015,.node []),(16071,.node [])]),(12280,.node [(16039,.node []),(16071,.node [])]),(14031,.node [(16368,.node [])]),(14262,.node [(15345,.node [])]),(14309,.node []),(14310,.node []),(14322,.node [(16015,.node [])]),(14324,.node []),(15345,.node [(16030,.node []),(16054,.node [])]),(15857,.node [(16030,.node [])]),(15858,.node []),(16015,.node [(16368,.node [])]),(16030,.node [(16353,.node [])]),(16039,.node []),(16054,.node []),(16071,.node []),(16101,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1279 : Common74.tested7 word24_1279 [7660, 7006, 5821, 15467, 3995, 15239, 9847, 511] 66 tree24_1279 = true := by decide +kernel

def word24_1280 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 208, 149, 198]
def tree24_1280 : Cert := .node [(16357,.node []),(16370,.node []),(16372,.node []),(8165,.node [(15098,.node []),(16090,.node [])]),(8178,.node [(11983,.node []),(15829,.node []),(16077,.node [])]),(8180,.node [(16075,.node [])]),(11983,.node [(14324,.node [])]),(12214,.node [(15225,.node [])]),(12261,.node []),(12262,.node []),(12274,.node []),(12276,.node []),(14074,.node [(15333,.node []),(15829,.node []),(16293,.node []),(16325,.node [])]),(14309,.node [(15098,.node []),(16090,.node [])]),(14313,.node []),(14314,.node []),(14322,.node [(16077,.node [])]),(14324,.node [(15567,.node []),(16075,.node []),(16203,.node [])]),(14328,.node []),(15098,.node [(15829,.node []),(16269,.node []),(16293,.node []),(16308,.node []),(16325,.node [])]),(15225,.node [(15798,.node [])]),(15317,.node []),(15333,.node [(16090,.node [])]),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node [(16077,.node [])]),(15348,.node [(16075,.node [])]),(15352,.node []),(15567,.node []),(15798,.node []),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16075,.node [(16308,.node [])]),(16077,.node [(16306,.node [])]),(16090,.node [(16293,.node [])]),(16092,.node []),(16101,.node []),(16114,.node [(16269,.node [])]),(16116,.node []),(16203,.node []),(16229,.node []),(16242,.node []),(16244,.node []),(16269,.node []),(16284,.node []),(16293,.node []),(16306,.node []),(16308,.node []),(16325,.node []),(16329,.node []),(16330,.node []),(16338,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1280 : Common74.tested7 word24_1280 [11756, 7006, 3773, 15467, 10139, 15239, 5751, 511] 66 tree24_1280 = true := by decide +kernel

def word24_1281 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 162, 208, 150, 197]
def tree24_1281 : Cert := .node [(16079,.node []),(7887,.node []),(8118,.node [(15098,.node []),(15225,.node []),(16075,.node [])]),(11983,.node []),(12261,.node [(15098,.node []),(16090,.node [])]),(12276,.node [(14031,.node []),(15098,.node []),(16075,.node [])]),(14031,.node [(15225,.node [(15798,.node [])]),(15348,.node []),(15352,.node []),(15798,.node []),(16308,.node [])]),(15055,.node []),(15098,.node [(15317,.node []),(15829,.node []),(16269,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16340,.node [])]),(15225,.node [(15798,.node []),(16054,.node [])]),(15317,.node [(16090,.node [])]),(15333,.node [(16090,.node [])]),(15337,.node [(16030,.node []),(16054,.node [])]),(15345,.node [(16030,.node []),(16054,.node []),(16078,.node []),(16090,.node []),(16092,.node [])]),(15348,.node [(16075,.node []),(16090,.node [])]),(15352,.node [(16015,.node []),(16039,.node []),(16054,.node []),(16071,.node [])]),(15567,.node []),(15798,.node []),(15829,.node []),(15951,.node []),(16015,.node []),(16030,.node []),(16039,.node [(16344,.node [])]),(16054,.node [(16329,.node [])]),(16071,.node []),(16075,.node [(16308,.node [])]),(16077,.node []),(16078,.node []),(16090,.node [(16293,.node [])]),(16092,.node []),(16269,.node []),(16284,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1281 : Common74.tested7 word24_1281 [7660, 11102, 3773, 15467, 10139, 15239, 5751, 511] 66 tree24_1281 = true := by decide +kernel

def word24_1282 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 176, 193, 150, 198]
def tree24_1282 : Cert := .node [(14031,.node []),(14127,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16078,.node []),(16173,.node [])]
theorem cert24_1282 : Common74.tested7 word24_1282 [13804, 3934, 3773, 15467, 11163, 15239, 5751, 511] 66 tree24_1282 = true := by decide +kernel

def word24_1283 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 176, 194, 149, 198]
def tree24_1283 : Cert := .node [(14201,.node []),(14309,.node [(15098,.node [])]),(14313,.node []),(14321,.node []),(14328,.node []),(15098,.node []),(15225,.node []),(16217,.node []),(16229,.node []),(16241,.node [])]
theorem cert24_1283 : Common74.tested7 word24_1283 [11756, 5982, 3773, 15467, 11163, 15239, 5751, 511] 66 tree24_1283 = true := by decide +kernel

def word24_1284 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 176, 194, 150, 197]
def tree24_1284 : Cert := .node [(14031,.node [(15225,.node [(15798,.node [])]),(15348,.node []),(15352,.node []),(15798,.node [])]),(15098,.node [(15829,.node [])]),(15225,.node [(15798,.node [])]),(15348,.node []),(15352,.node []),(15798,.node [(16217,.node [])]),(15829,.node []),(16078,.node []),(16090,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1284 : Common74.tested7 word24_1284 [7660, 10078, 3773, 15467, 11163, 15239, 5751, 511] 66 tree24_1284 = true := by decide +kernel

def word24_1285 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 176, 194, 196, 147]
def tree24_1285 : Cert := .node [(12262,.node [(15225,.node [])]),(12274,.node []),(15098,.node []),(15225,.node []),(16102,.node []),(16114,.node [])]
theorem cert24_1285 : Common74.tested7 word24_1285 [7660, 5982, 11965, 15467, 7067, 15239, 9847, 511] 65 tree24_1285 = true := by decide +kernel

def word24_1286 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 176, 194, 196, 150]
def tree24_1286 : Cert := .node [(15098,.node []),(15225,.node [])]
theorem cert24_1286 : Common74.tested7 word24_1286 [15852, 5982, 3773, 15467, 7067, 15239, 9847, 511] 65 tree24_1286 = true := by decide +kernel

def word24_1287 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 176, 194, 196, 151]
def tree24_1287 : Cert := .node [(12262,.node [(15225,.node [])]),(12274,.node [(15225,.node [])]),(14309,.node [(15098,.node [])]),(14321,.node [(15098,.node [])]),(15098,.node []),(15225,.node []),(16102,.node []),(16114,.node []),(16229,.node []),(16241,.node [])]
theorem cert24_1287 : Common74.tested7 word24_1287 [7660, 5982, 3773, 15467, 7067, 15239, 9847, 511] 66 tree24_1287 = true := by decide +kernel

def word24_1288 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 193, 208, 150, 166]
def tree24_1288 : Cert := .node [(15055,.node []),(15151,.node []),(15286,.node []),(15317,.node []),(15567,.node []),(15663,.node []),(15798,.node []),(15829,.node [])]
theorem cert24_1288 : Common74.tested7 word24_1288 [14828, 3934, 3773, 15467, 10139, 8071, 12919, 511] 66 tree24_1288 = true := by decide +kernel

def word24_1289 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 194, 196, 147, 180]
def tree24_1289 : Cert := .node [(7930,.node []),(8057,.node [(14310,.node [])]),(14074,.node []),(14201,.node []),(14262,.node []),(14310,.node [(16185,.node [])]),(14314,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15345,.node [(16030,.node [])]),(15348,.node []),(15934,.node []),(16030,.node [(16241,.node [])]),(16054,.node []),(16058,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16185,.node []),(16188,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1289 : Common74.tested7 word24_1289 [11756, 11102, 5821, 15467, 3995, 8071, 12919, 511] 66 tree24_1289 = true := by decide +kernel

def word24_1290 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 194, 196, 150, 177]
def tree24_1290 : Cert := .node [(16122,.node []),(16249,.node []),(7930,.node []),(8057,.node []),(12026,.node [(15333,.node [])]),(12153,.node [(14310,.node [])]),(14074,.node []),(14127,.node [(15352,.node []),(16090,.node [])]),(14201,.node []),(14310,.node [(16185,.node []),(16217,.node [])]),(14314,.node []),(14322,.node [(16173,.node [])]),(14328,.node [(15055,.node [])]),(15055,.node [(16185,.node [])]),(15098,.node []),(15225,.node []),(15333,.node [(16058,.node []),(16090,.node [])]),(15337,.node []),(15345,.node [(16078,.node [])]),(15352,.node []),(15610,.node []),(15737,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(16058,.node []),(16078,.node []),(16090,.node []),(16102,.node []),(16106,.node []),(16114,.node []),(16120,.node []),(16173,.node []),(16185,.node []),(16217,.node []),(16229,.node []),(16233,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1290 : Common74.tested7 word24_1290 [7660, 11102, 9917, 15467, 3995, 8071, 12919, 511] 66 tree24_1290 = true := by decide +kernel

def word24_1291 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 194, 208, 149, 166]
def tree24_1291 : Cert := .node [(16370,.node []),(8178,.node []),(12274,.node [(15317,.node []),(16157,.node [])]),(14074,.node []),(14201,.node [(16306,.node [])]),(14314,.node [(15317,.node []),(16213,.node [])]),(14322,.node [(16157,.node [])]),(14324,.node [(16179,.node []),(16203,.node [])]),(14328,.node [(16179,.node [])]),(15098,.node []),(15225,.node []),(15317,.node [(15858,.node [])]),(15333,.node [(16090,.node [])]),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15858,.node [(16157,.node [])]),(15963,.node []),(15965,.node [(16306,.node [])]),(16090,.node []),(16114,.node [(16157,.node [])]),(16157,.node []),(16179,.node []),(16203,.node []),(16211,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16306,.node []),(16330,.node []),(16338,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1291 : Common74.tested7 word24_1291 [11756, 7006, 3773, 15467, 10139, 8071, 12919, 511] 66 tree24_1291 = true := by decide +kernel

def word24_1292 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 194, 208, 150, 165]
def tree24_1292 : Cert := .node [(8178,.node [(15055,.node [])]),(14127,.node [(15348,.node []),(16368,.node [])]),(14201,.node []),(14310,.node [(16217,.node [])]),(14314,.node [(15317,.node []),(16213,.node [])]),(14324,.node [(15151,.node []),(16203,.node [])]),(14328,.node [(15055,.node []),(16167,.node []),(16199,.node [])]),(15055,.node [(16368,.node [])]),(15151,.node [(16368,.node [])]),(15225,.node []),(15317,.node []),(15333,.node []),(15334,.node [(16217,.node [])]),(15337,.node []),(15338,.node [(16213,.node [])]),(15345,.node [(16143,.node [])]),(15348,.node [(16203,.node [])]),(15352,.node [(16167,.node []),(16199,.node [])]),(15857,.node []),(15858,.node []),(15951,.node []),(15965,.node []),(16143,.node []),(16157,.node []),(16167,.node []),(16199,.node []),(16203,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16244,.node []),(16330,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1292 : Common74.tested7 word24_1292 [7660, 11102, 3773, 15467, 10139, 8071, 12919, 511] 66 tree24_1292 = true := by decide +kernel

def word24_1293 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 193, 212]
def tree24_1293 : Cert := .node [(8178,.node []),(12274,.node [(15829,.node [])]),(14201,.node [(15346,.node [])]),(14324,.node []),(14328,.node []),(15346,.node []),(15829,.node []),(15860,.node []),(15864,.node []),(16248,.node []),(16340,.node []),(16368,.node [])]
theorem cert24_1293 : Common74.tested7 word24_1293 [11244, 13662, 7869, 15467, 7067, 14215, 3703, 511] 65 tree24_1293 = true := by decide +kernel

def word24_1294 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 196, 85]
def tree24_1294 : Cert := .node [(12274,.node []),(14201,.node []),(15829,.node []),(15860,.node []),(15864,.node []),(16248,.node [])]
theorem cert24_1294 : Common74.tested7 word24_1294 [7148, 13662, 3773, 15467, 7067, 14215, 3703, 8703] 65 tree24_1294 = true := by decide +kernel

def word24_1295 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 196, 208]
def tree24_1295 : Cert := .node [(12274,.node [(7637,.node []),(11733,.node []),(15573,.node []),(15825,.node [])])]
theorem cert24_1295 : Common74.tested7 word24_1295 [15340, 13662, 11965, 15467, 7067, 14215, 3703, 511] 64 tree24_1295 = true := by decide +kernel

def word24_1296 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 196, 209]
def tree24_1296 : Cert := .node [(12274,.node [(15829,.node [(14927,.node []),(15147,.node []),(15179,.node [])])]),(14201,.node []),(15829,.node []),(15860,.node []),(15864,.node []),(16248,.node [])]
theorem cert24_1296 : Common74.tested7 word24_1296 [7148, 13662, 11965, 15467, 7067, 14215, 3703, 511] 65 tree24_1296 = true := by decide +kernel

def word24_1297 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 196, 212]
def tree24_1297 : Cert := .node [(12274,.node [])]
theorem cert24_1297 : Common74.tested7 word24_1297 [15340, 13662, 3773, 15467, 7067, 14215, 3703, 511] 65 tree24_1297 = true := by decide +kernel

def word24_1298 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 196, 213]
def tree24_1298 : Cert := .node [(12274,.node [(15829,.node [])]),(14201,.node []),(15829,.node []),(15860,.node []),(15864,.node []),(16248,.node [])]
theorem cert24_1298 : Common74.tested7 word24_1298 [7148, 13662, 3773, 15467, 7067, 14215, 3703, 511] 66 tree24_1298 = true := by decide +kernel

def word24_1299 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 197, 212]
def tree24_1299 : Cert := .node [(8178,.node [(15829,.node [])]),(12274,.node [(15829,.node [])]),(14201,.node [(15346,.node [])]),(14313,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15346,.node [(15829,.node [])]),(15829,.node []),(15860,.node []),(15864,.node []),(16248,.node []),(16340,.node []),(16368,.node [])]
theorem cert24_1299 : Common74.tested7 word24_1299 [11244, 13662, 3773, 15467, 7067, 14215, 3703, 511] 66 tree24_1299 = true := by decide +kernel

def word24_1300 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 138, 145, 162, 208, 197]
def tree24_1300 : Cert := .node [(8178,.node [(15829,.node [(14927,.node [])])]),(12274,.node [(15829,.node [(14927,.node [])])]),(14201,.node [(15346,.node [])]),(14313,.node []),(14321,.node []),(14328,.node []),(15346,.node [(15829,.node [])]),(15829,.node []),(15860,.node []),(16368,.node [])]
theorem cert24_1300 : Common74.tested7 word24_1300 [7148, 13662, 7869, 15467, 11163, 14215, 3703, 511] 65 tree24_1300 = true := by decide +kernel

def part24_060 : List (List Nat) := [word24_1271,word24_1272,word24_1273,word24_1274,word24_1275,word24_1276,word24_1277,word24_1278,word24_1279,word24_1280,word24_1281,word24_1282,word24_1283,word24_1284,word24_1285,word24_1286,word24_1287,word24_1288,word24_1289,word24_1290,word24_1291,word24_1292,word24_1293,word24_1294,word24_1295,word24_1296,word24_1297,word24_1298,word24_1299,word24_1300]
theorem done24_060 (U : List Nat) (h : U ∈ part24_060) : fastFinish U = false := by
  simp only [part24_060,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1271
  · exact Common74.sound _ _ _ _ cert24_1272
  · exact Common74.sound _ _ _ _ cert24_1273
  · exact Common74.sound _ _ _ _ cert24_1274
  · exact Common74.sound _ _ _ _ cert24_1275
  · exact Common74.sound _ _ _ _ cert24_1276
  · exact Common74.sound _ _ _ _ cert24_1277
  · exact Common74.sound _ _ _ _ cert24_1278
  · exact Common74.sound _ _ _ _ cert24_1279
  · exact Common74.sound _ _ _ _ cert24_1280
  · exact Common74.sound _ _ _ _ cert24_1281
  · exact Common74.sound _ _ _ _ cert24_1282
  · exact Common74.sound _ _ _ _ cert24_1283
  · exact Common74.sound _ _ _ _ cert24_1284
  · exact Common74.sound _ _ _ _ cert24_1285
  · exact Common74.sound _ _ _ _ cert24_1286
  · exact Common74.sound _ _ _ _ cert24_1287
  · exact Common74.sound _ _ _ _ cert24_1288
  · exact Common74.sound _ _ _ _ cert24_1289
  · exact Common74.sound _ _ _ _ cert24_1290
  · exact Common74.sound _ _ _ _ cert24_1291
  · exact Common74.sound _ _ _ _ cert24_1292
  · exact Common74.sound _ _ _ _ cert24_1293
  · exact Common74.sound _ _ _ _ cert24_1294
  · exact Common74.sound _ _ _ _ cert24_1295
  · exact Common74.sound _ _ _ _ cert24_1296
  · exact Common74.sound _ _ _ _ cert24_1297
  · exact Common74.sound _ _ _ _ cert24_1298
  · exact Common74.sound _ _ _ _ cert24_1299
  · exact Common74.sound _ _ _ _ cert24_1300
end Phase75
#print axioms Phase75.done24_060
