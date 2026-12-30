module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1372 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 145, 194, 196, 150, 169]
def tree24_1372 : Cert := .node [(16122,.node []),(16249,.node []),(7930,.node []),(8057,.node []),(12026,.node [(14309,.node []),(15333,.node [])]),(12153,.node [(14310,.node []),(15334,.node [])]),(14074,.node []),(14201,.node []),(14309,.node [(16058,.node []),(16090,.node [])]),(14310,.node [(16185,.node []),(16217,.node [])]),(14313,.node []),(14314,.node []),(14321,.node [(16078,.node []),(16174,.node [])]),(14322,.node [(16077,.node []),(16173,.node [])]),(14328,.node []),(15098,.node []),(15225,.node []),(15333,.node [(16058,.node []),(16090,.node [])]),(15334,.node [(16185,.node []),(16217,.node [])]),(15337,.node []),(15338,.node []),(15345,.node [(16078,.node []),(16174,.node [])]),(15346,.node [(16077,.node []),(16173,.node [])]),(15352,.node []),(15610,.node []),(15737,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(16058,.node []),(16077,.node []),(16078,.node []),(16090,.node []),(16101,.node []),(16102,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16173,.node []),(16174,.node []),(16185,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16233,.node []),(16234,.node []),(16241,.node []),(16242,.node []),(16248,.node [])]
theorem cert24_1372 : Common74.tested7 word24_1372 [7660, 11102, 9917, 7787, 11675, 8071, 12919, 511] 66 tree24_1372 = true := by decide +kernel

def word24_1373 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 145, 194, 196, 154, 165]
def tree24_1373 : Cert := .node [(16249,.node []),(7930,.node []),(8057,.node []),(12153,.node []),(14201,.node []),(14313,.node [(15286,.node []),(16182,.node [])]),(14321,.node []),(14328,.node []),(15225,.node []),(15286,.node [(16105,.node []),(16233,.node [])]),(15337,.node [(16182,.node [])]),(15345,.node []),(15348,.node []),(15352,.node []),(15737,.node []),(15993,.node []),(15996,.node []),(16105,.node [(16182,.node [])]),(16113,.node []),(16120,.node []),(16182,.node []),(16185,.node []),(16188,.node []),(16217,.node []),(16233,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1373 : Common74.tested7 word24_1373 [7660, 11102, 5821, 11883, 11675, 8071, 12919, 511] 66 tree24_1373 = true := by decide +kernel

def word24_1374 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 145, 194, 208, 141, 166]
def tree24_1374 : Cert := .node [(16370,.node []),(8178,.node []),(12274,.node [(15317,.node [])]),(14074,.node []),(14201,.node [(16306,.node [])]),(14293,.node [(15338,.node [])]),(14309,.node [(16090,.node [])]),(14313,.node []),(14314,.node [(15317,.node [])]),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15225,.node []),(15317,.node [(15858,.node [])]),(15333,.node [(16090,.node [])]),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15858,.node []),(16090,.node []),(16114,.node []),(16242,.node []),(16244,.node []),(16306,.node []),(16330,.node []),(16338,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1374 : Common74.tested7 word24_1374 [11756, 7006, 3773, 11883, 13723, 8071, 12919, 511] 66 tree24_1374 = true := by decide +kernel

def word24_1375 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 145, 194, 208, 142, 165]
def tree24_1375 : Cert := .node [(14127,.node [(15348,.node []),(15352,.node [])]),(14201,.node [(15286,.node []),(16182,.node [])]),(15151,.node []),(15225,.node [(15286,.node []),(16182,.node [])]),(15286,.node []),(15317,.node []),(15333,.node []),(15337,.node [(16182,.node [])]),(15345,.node [(16182,.node [])]),(15348,.node []),(15352,.node [(16182,.node [])]),(16182,.node []),(16244,.node [])]
theorem cert24_1375 : Common74.tested7 word24_1375 [7660, 11102, 3773, 11883, 13723, 8071, 12919, 511] 66 tree24_1375 = true := by decide +kernel

def word24_1376 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 168, 194, 196]
def tree24_1376 : Cert := .node []
theorem cert24_1376 : Common74.tested7 word24_1376 [16364, 11614, 6845, 13931, 14747, 14215, 3703, 511] 64 tree24_1376 = true := by decide +kernel

def word24_1377 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 168, 194, 197]
def tree24_1377 : Cert := .node [(15345,.node []),(15346,.node []),(15737,.node []),(15798,.node []),(15857,.node []),(15858,.node []),(16157,.node []),(16217,.node []),(16305,.node []),(16306,.node []),(16337,.node []),(16338,.node [])]
theorem cert24_1377 : Common74.tested7 word24_1377 [8172, 11614, 6845, 13931, 14747, 14215, 3703, 511] 65 tree24_1377 = true := by decide +kernel

def word24_1378 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 168, 195, 197]
def tree24_1378 : Cert := .node [(14262,.node [(15225,.node []),(15737,.node [])]),(14293,.node [(15098,.node []),(15610,.node [])]),(15098,.node []),(15225,.node []),(15317,.node []),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node []),(15352,.node []),(15610,.node []),(15737,.node []),(15798,.node []),(15849,.node []),(15850,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(16030,.node []),(16058,.node []),(16090,.node []),(16157,.node []),(16185,.node []),(16217,.node []),(16269,.node []),(16270,.node []),(16277,.node []),(16278,.node []),(16284,.node []),(16297,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16312,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_1378 : Common74.tested7 word24_1378 [4076, 11614, 6845, 13931, 14747, 14215, 3703, 511] 66 tree24_1378 = true := by decide +kernel

def word24_1379 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 194, 141, 225]
def tree24_1379 : Cert := .node [(14293,.node [(15850,.node [])]),(15345,.node []),(15346,.node []),(15610,.node []),(15829,.node []),(15845,.node [(16090,.node [])]),(15850,.node [(16213,.node [])]),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16090,.node []),(16213,.node []),(16305,.node []),(16306,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_1379 : Common74.tested7 word24_1379 [4076, 13662, 10941, 11883, 14747, 8071, 5751, 511] 66 tree24_1379 = true := by decide +kernel

def word24_1380 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 194, 165, 201]
def tree24_1380 : Cert := .node [(14262,.node []),(14293,.node []),(15346,.node [(15965,.node [])]),(15663,.node []),(15737,.node []),(15798,.node []),(15860,.node []),(15864,.node []),(15965,.node [(16306,.node [])]),(16157,.node []),(16182,.node []),(16213,.node []),(16217,.node []),(16306,.node []),(16344,.node [])]
theorem cert24_1380 : Common74.tested7 word24_1380 [4076, 13662, 10941, 7787, 14747, 12167, 5751, 511] 66 tree24_1380 = true := by decide +kernel

def word24_1381 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 194, 169, 197]
def tree24_1381 : Cert := .node [(14262,.node [(15849,.node [])]),(14293,.node [(15850,.node [])]),(15345,.node []),(15346,.node [(15965,.node [])]),(15610,.node []),(15737,.node []),(15798,.node []),(15829,.node []),(15845,.node [(16090,.node [])]),(15846,.node [(16217,.node [])]),(15849,.node [(16182,.node [])]),(15850,.node [(16213,.node [])]),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(16090,.node []),(16157,.node []),(16182,.node []),(16213,.node []),(16217,.node []),(16305,.node []),(16306,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_1381 : Common74.tested7 word24_1381 [4076, 13662, 6845, 11883, 14747, 12167, 5751, 511] 66 tree24_1381 = true := by decide +kernel

def word24_1382 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 194, 196, 169]
def tree24_1382 : Cert := .node []
theorem cert24_1382 : Common74.tested7 word24_1382 [8172, 13662, 10941, 7787, 14747, 8071, 9847, 511] 65 tree24_1382 = true := by decide +kernel

def word24_1383 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 200, 163, 197]
def tree24_1383 : Cert := .node [(14262,.node [(15737,.node []),(15849,.node []),(15857,.node []),(15864,.node []),(16217,.node [])]),(14293,.node [(15098,.node []),(15352,.node []),(15610,.node []),(15864,.node []),(16058,.node [])]),(15098,.node []),(15352,.node []),(15567,.node []),(15610,.node []),(15737,.node []),(15849,.node [(15934,.node [])]),(15857,.node [(15934,.node [])]),(15864,.node []),(15934,.node [(16329,.node []),(16337,.node [])]),(15965,.node []),(16058,.node []),(16090,.node []),(16217,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1383 : Common74.tested7 word24_1383 [4076, 11614, 6845, 13931, 14747, 12167, 5751, 511] 66 tree24_1383 = true := by decide +kernel

def word24_1384 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 148, 224, 139, 197]
def tree24_1384 : Cert := .node [(16310,.node []),(8118,.node []),(12214,.node []),(12245,.node []),(14262,.node []),(15286,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16182,.node []),(16278,.node []),(16284,.node []),(16294,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16326,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1384 : Common74.tested7 word24_1384 [4076, 11614, 6845, 11883, 14747, 14215, 5751, 511] 66 tree24_1384 = true := by decide +kernel

def word24_1385 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 168, 194, 149, 197]
def tree24_1385 : Cert := .node [(16369,.node []),(16370,.node []),(8177,.node []),(8178,.node [(16157,.node [])]),(12273,.node []),(12274,.node [(15965,.node [])]),(14074,.node [(15845,.node [])]),(14201,.node [(15846,.node [])]),(14293,.node [(14314,.node []),(15346,.node []),(16354,.node [])]),(14313,.node [(15798,.node []),(16338,.node [])]),(14314,.node [(15829,.node []),(16213,.node []),(16337,.node [])]),(14321,.node []),(14322,.node []),(14328,.node []),(15345,.node []),(15346,.node [(15737,.node [])]),(15737,.node [(15846,.node []),(16354,.node [])]),(15798,.node []),(15829,.node []),(15845,.node [(16242,.node [])]),(15846,.node [(16217,.node []),(16241,.node [])]),(15857,.node []),(15858,.node []),(15860,.node []),(15965,.node []),(16113,.node []),(16114,.node []),(16157,.node []),(16213,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16305,.node []),(16306,.node []),(16337,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1385 : Common74.tested7 word24_1385 [4076, 13662, 3773, 14955, 11675, 15239, 5751, 511] 66 tree24_1385 = true := by decide +kernel

def word24_1386 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 168, 196, 149, 195]
def tree24_1386 : Cert := .node [(16122,.node [(15845,.node [])]),(16341,.node [(14314,.node [])]),(16369,.node []),(16370,.node []),(7930,.node [(12245,.node []),(15317,.node []),(15845,.node []),(16277,.node []),(16325,.node [])]),(8149,.node [(12026,.node []),(14314,.node []),(15098,.node []),(16058,.node []),(16106,.node [])]),(8177,.node [(16030,.node []),(16078,.node [])]),(8178,.node [(16077,.node [])]),(12026,.node [(15317,.node []),(15845,.node []),(16213,.node []),(16325,.node [])]),(12245,.node [(14314,.node []),(15098,.node []),(15994,.node []),(16106,.node [])]),(12273,.node [(16078,.node [])]),(12274,.node [(15965,.node []),(16077,.node [])]),(14074,.node [(15317,.node []),(15845,.node []),(16325,.node [])]),(14201,.node [(15286,.node []),(15798,.node []),(15846,.node []),(16078,.node []),(16278,.node []),(16326,.node [])]),(14293,.node [(14314,.node []),(15098,.node []),(15338,.node []),(15346,.node []),(15352,.node []),(16106,.node []),(16354,.node [])]),(14313,.node [(15286,.node []),(15798,.node []),(16278,.node []),(16326,.node []),(16338,.node []),(16340,.node [])]),(14314,.node [(15317,.node []),(15829,.node []),(15965,.node []),(16085,.node []),(16213,.node []),(16277,.node []),(16325,.node []),(16337,.node []),(16340,.node [])]),(14321,.node [(15286,.node []),(16078,.node []),(16326,.node [])]),(14322,.node [(15317,.node []),(16077,.node []),(16325,.node [])]),(14328,.node [(15286,.node []),(15317,.node []),(16325,.node []),(16326,.node [])]),(15098,.node [(15829,.node []),(15845,.node []),(15857,.node []),(15860,.node [])]),(15225,.node [(15798,.node []),(15846,.node []),(15858,.node []),(15860,.node [])]),(15286,.node []),(15317,.node [(15610,.node [])]),(15333,.node [(15610,.node [])]),(15334,.node []),(15337,.node []),(15338,.node []),(15345,.node [(15610,.node [])]),(15346,.node []),(15348,.node [(15610,.node [])]),(15352,.node []),(15610,.node [(15845,.node []),(16325,.node []),(16353,.node [])]),(15798,.node [(15993,.node []),(16077,.node []),(16105,.node [])]),(15829,.node [(16106,.node [])]),(15845,.node [(15994,.node []),(16030,.node []),(16058,.node []),(16090,.node []),(16106,.node []),(16114,.node []),(16120,.node [])]),(15846,.node [(15993,.node []),(16105,.node []),(16113,.node []),(16120,.node [])]),(15857,.node [(16078,.node []),(16106,.node [])]),(15858,.node [(16077,.node []),(16105,.node [])]),(15860,.node [(16105,.node []),(16106,.node [])]),(15965,.node []),(15993,.node []),(15994,.node []),(16030,.node []),(16058,.node []),(16077,.node []),(16078,.node []),(16085,.node []),(16090,.node []),(16092,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16213,.node []),(16241,.node []),(16242,.node []),(16277,.node []),(16278,.node []),(16305,.node []),(16306,.node []),(16325,.node []),(16326,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1386 : Common74.tested7 word24_1386 [4076, 7518, 9917, 14955, 11675, 15239, 5751, 511] 66 tree24_1386 = true := by decide +kernel

def word24_1387 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 196, 208, 139, 165]
def tree24_1387 : Cert := .node [(16369,.node []),(16370,.node []),(8177,.node []),(8178,.node []),(12273,.node []),(12274,.node []),(14201,.node []),(14262,.node []),(14310,.node []),(14313,.node []),(14321,.node []),(14322,.node []),(14324,.node [(16083,.node [])]),(14328,.node [(16083,.node [])]),(15345,.node []),(15346,.node []),(15857,.node []),(15858,.node []),(16051,.node []),(16083,.node []),(16113,.node []),(16114,.node []),(16179,.node []),(16211,.node []),(16241,.node []),(16242,.node []),(16305,.node []),(16306,.node []),(16337,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1387 : Common74.tested7 word24_1387 [4076, 11614, 6845, 11883, 13723, 8071, 12919, 511] 66 tree24_1387 = true := by decide +kernel

def word24_1388 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 146, 196, 208, 141, 163]
def tree24_1388 : Cert := .node [(8177,.node []),(12274,.node []),(14031,.node [(16368,.node [])]),(14074,.node [(14293,.node []),(15857,.node []),(16337,.node [])]),(14293,.node [(15346,.node []),(16114,.node [])]),(14324,.node [(16083,.node [])]),(14328,.node [(16083,.node [])]),(15346,.node []),(15857,.node []),(15903,.node [(16368,.node [])]),(16083,.node []),(16114,.node []),(16337,.node []),(16368,.node [])]
theorem cert24_1388 : Common74.tested7 word24_1388 [4076, 7518, 10941, 11883, 13723, 8071, 12919, 511] 66 tree24_1388 = true := by decide +kernel

def word24_1389 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 164, 194, 204]
def tree24_1389 : Cert := .node [(14322,.node []),(15334,.node []),(15348,.node []),(15352,.node []),(16344,.node [])]
theorem cert24_1389 : Common74.tested7 word24_1389 [15596, 11102, 6077, 7531, 15003, 14215, 3703, 511] 65 tree24_1389 = true := by decide +kernel

def word24_1390 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 164, 198, 204]
def tree24_1390 : Cert := .node [(14074,.node []),(14259,.node []),(14262,.node [(16217,.node [])]),(14266,.node []),(14291,.node []),(14310,.node [(16217,.node [])]),(14321,.node [(16174,.node [])]),(14322,.node [(16217,.node [])]),(14324,.node [(16217,.node [])]),(14328,.node []),(15055,.node []),(15334,.node [(16217,.node [])]),(15345,.node [(16174,.node [])]),(15348,.node []),(15352,.node []),(15567,.node []),(15795,.node []),(15798,.node [(16217,.node [])]),(15802,.node []),(15827,.node []),(16043,.node []),(16075,.node []),(16078,.node []),(16092,.node []),(16174,.node [(16337,.node [])]),(16217,.node [(16294,.node [])]),(16267,.node []),(16270,.node []),(16291,.node []),(16294,.node []),(16298,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16323,.node []),(16326,.node []),(16329,.node []),(16332,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1390 : Common74.tested7 word24_1390 [15596, 11102, 1981, 7531, 15003, 14215, 3703, 511] 66 tree24_1390 = true := by decide +kernel

def word24_1391 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 164, 200, 198]
def tree24_1391 : Cert := .node [(14322,.node []),(15795,.node []),(15802,.node []),(15827,.node []),(16298,.node [])]
theorem cert24_1391 : Common74.tested7 word24_1391 [15596, 7006, 6077, 11627, 15003, 14215, 3703, 511] 65 tree24_1391 = true := by decide +kernel

def word24_1392 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 194, 196, 172]
def tree24_1392 : Cert := .node [(8178,.node []),(14310,.node [(15352,.node [])]),(14321,.node [(15334,.node [])]),(14324,.node []),(14328,.node [(15334,.node [])]),(15334,.node []),(15348,.node []),(15352,.node []),(15858,.node []),(16230,.node []),(16244,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1392 : Common74.tested7 word24_1392 [15596, 13150, 4029, 7531, 15003, 8071, 9847, 511] 65 tree24_1392 = true := by decide +kernel

def word24_1393 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 196, 166, 204]
def tree24_1393 : Cert := .node [(8115,.node [(16092,.node [])]),(8118,.node [(16217,.node [])]),(8122,.node []),(8147,.node [(15348,.node []),(15352,.node [])]),(12273,.node []),(12276,.node []),(12280,.node []),(14259,.node [(16092,.node [])]),(14262,.node [(15827,.node []),(16217,.node [])]),(14266,.node [(15827,.node [])]),(14291,.node [(15348,.node []),(15352,.node []),(15798,.node []),(15802,.node []),(16092,.node [])]),(15345,.node []),(15348,.node []),(15352,.node []),(15567,.node []),(15795,.node []),(15798,.node [(16217,.node [])]),(15802,.node []),(15827,.node []),(16092,.node []),(16217,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16332,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1393 : Common74.tested7 word24_1393 [15596, 11102, 1981, 7531, 15003, 12167, 5751, 511] 66 tree24_1393 = true := by decide +kernel

def word24_1394 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 196, 172, 198]
def tree24_1394 : Cert := .node [(16358,.node []),(16369,.node []),(16372,.node []),(16376,.node []),(8166,.node [(15345,.node []),(15352,.node []),(16217,.node [])]),(8177,.node [(15334,.node []),(16078,.node []),(16174,.node [])]),(8180,.node []),(8184,.node [(15334,.node [])]),(12026,.node []),(12214,.node []),(12218,.node []),(12262,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(14310,.node [(15345,.node []),(15352,.node []),(16217,.node [])]),(14321,.node [(15334,.node []),(16078,.node []),(16174,.node [])]),(14324,.node []),(14328,.node [(15334,.node [])]),(15334,.node [(16217,.node [])]),(15345,.node [(16174,.node [])]),(15348,.node []),(15352,.node []),(15610,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16078,.node []),(16092,.node []),(16102,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16174,.node []),(16217,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node []),(16270,.node []),(16294,.node []),(16298,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16329,.node []),(16332,.node []),(16337,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1394 : Common74.tested7 word24_1394 [15596, 7006, 1981, 11627, 15003, 12167, 5751, 511] 66 tree24_1394 = true := by decide +kernel

def word24_1395 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 146, 196, 200, 166]
def tree24_1395 : Cert := .node [(12211,.node []),(12214,.node []),(12218,.node []),(12243,.node []),(15795,.node []),(15802,.node []),(15827,.node [])]
theorem cert24_1395 : Common74.tested7 word24_1395 [15596, 7006, 6077, 11627, 15003, 8071, 9847, 511] 65 tree24_1395 = true := by decide +kernel

def word24_1396 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 78]
def tree24_1396 : Cert := .node [(12218,.node []),(14321,.node []),(14324,.node []),(15098,.node []),(15286,.node []),(15290,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(16058,.node []),(16308,.node []),(16312,.node []),(16340,.node [])]
theorem cert24_1396 : Common74.tested7 word24_1396 [15596, 5982, 3005, 7531, 15003, 14215, 3703, 8703] 65 tree24_1396 = true := by decide +kernel

def word24_1397 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 142]
def tree24_1397 : Cert := .node [(12218,.node []),(14321,.node []),(14324,.node []),(15098,.node []),(15286,.node []),(15290,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(16058,.node []),(16308,.node []),(16312,.node []),(16340,.node [])]
theorem cert24_1397 : Common74.tested7 word24_1397 [15596, 5982, 3005, 7531, 15003, 14215, 11895, 511] 65 tree24_1397 = true := by decide +kernel

def word24_1398 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 198]
def tree24_1398 : Cert := .node [(12218,.node []),(14321,.node []),(14324,.node []),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1398 : Common74.tested7 word24_1398 [15596, 5982, 3005, 15723, 15003, 14215, 3703, 511] 65 tree24_1398 = true := by decide +kernel

def word24_1399 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 200]
def tree24_1399 : Cert := .node []
theorem cert24_1399 : Common74.tested7 word24_1399 [15596, 14174, 11197, 7531, 15003, 14215, 3703, 511] 64 tree24_1399 = true := by decide +kernel

def word24_1400 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 202]
def tree24_1400 : Cert := .node [(14324,.node []),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1400 : Common74.tested7 word24_1400 [15596, 5982, 11197, 7531, 15003, 14215, 3703, 511] 65 tree24_1400 = true := by decide +kernel

def word24_1401 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 204]
def tree24_1401 : Cert := .node [(12218,.node []),(14321,.node []),(15348,.node []),(15352,.node []),(16312,.node [])]
theorem cert24_1401 : Common74.tested7 word24_1401 [15596, 14174, 3005, 7531, 15003, 14215, 3703, 511] 65 tree24_1401 = true := by decide +kernel

def part24_064 : List (List Nat) := [word24_1372,word24_1373,word24_1374,word24_1375,word24_1376,word24_1377,word24_1378,word24_1379,word24_1380,word24_1381,word24_1382,word24_1383,word24_1384,word24_1385,word24_1386,word24_1387,word24_1388,word24_1389,word24_1390,word24_1391,word24_1392,word24_1393,word24_1394,word24_1395,word24_1396,word24_1397,word24_1398,word24_1399,word24_1400,word24_1401]
theorem done24_064 (U : List Nat) (h : U ∈ part24_064) : fastFinish U = false := by
  simp only [part24_064,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1372
  · exact Common74.sound _ _ _ _ cert24_1373
  · exact Common74.sound _ _ _ _ cert24_1374
  · exact Common74.sound _ _ _ _ cert24_1375
  · exact Common74.sound _ _ _ _ cert24_1376
  · exact Common74.sound _ _ _ _ cert24_1377
  · exact Common74.sound _ _ _ _ cert24_1378
  · exact Common74.sound _ _ _ _ cert24_1379
  · exact Common74.sound _ _ _ _ cert24_1380
  · exact Common74.sound _ _ _ _ cert24_1381
  · exact Common74.sound _ _ _ _ cert24_1382
  · exact Common74.sound _ _ _ _ cert24_1383
  · exact Common74.sound _ _ _ _ cert24_1384
  · exact Common74.sound _ _ _ _ cert24_1385
  · exact Common74.sound _ _ _ _ cert24_1386
  · exact Common74.sound _ _ _ _ cert24_1387
  · exact Common74.sound _ _ _ _ cert24_1388
  · exact Common74.sound _ _ _ _ cert24_1389
  · exact Common74.sound _ _ _ _ cert24_1390
  · exact Common74.sound _ _ _ _ cert24_1391
  · exact Common74.sound _ _ _ _ cert24_1392
  · exact Common74.sound _ _ _ _ cert24_1393
  · exact Common74.sound _ _ _ _ cert24_1394
  · exact Common74.sound _ _ _ _ cert24_1395
  · exact Common74.sound _ _ _ _ cert24_1396
  · exact Common74.sound _ _ _ _ cert24_1397
  · exact Common74.sound _ _ _ _ cert24_1398
  · exact Common74.sound _ _ _ _ cert24_1399
  · exact Common74.sound _ _ _ _ cert24_1400
  · exact Common74.sound _ _ _ _ cert24_1401
end Phase75
#print axioms Phase75.done24_064
