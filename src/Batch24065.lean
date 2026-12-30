module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1402 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 196, 206]
def tree24_1402 : Cert := .node [(12218,.node []),(14321,.node []),(14324,.node []),(15055,.node []),(15098,.node []),(15286,.node []),(15290,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(16043,.node []),(16058,.node []),(16308,.node []),(16312,.node []),(16340,.node [])]
theorem cert24_1402 : Common74.tested7 word24_1402 [15596, 5982, 3005, 7531, 15003, 14215, 3703, 511] 66 tree24_1402 = true := by decide +kernel

def word24_1403 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 198, 204]
def tree24_1403 : Cert := .node [(16314,.node []),(8122,.node []),(12218,.node []),(14074,.node []),(14259,.node []),(14266,.node []),(14291,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15055,.node []),(15098,.node []),(15286,.node []),(15290,.node []),(15334,.node []),(15346,.node [(16205,.node [])]),(15348,.node []),(15352,.node []),(15567,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node []),(16043,.node []),(16058,.node []),(16075,.node []),(16077,.node []),(16090,.node []),(16092,.node []),(16186,.node []),(16205,.node []),(16267,.node []),(16282,.node []),(16291,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16323,.node []),(16329,.node []),(16332,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1403 : Common74.tested7 word24_1403 [15596, 10078, 3005, 7531, 15003, 14215, 3703, 511] 66 tree24_1403 = true := by decide +kernel

def word24_1404 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 162, 200, 198]
def tree24_1404 : Cert := .node [(12218,.node []),(14322,.node []),(15346,.node []),(15795,.node []),(15798,.node []),(15827,.node []),(16306,.node []),(16338,.node [])]
theorem cert24_1404 : Common74.tested7 word24_1404 [15596, 5982, 7101, 11627, 15003, 14215, 3703, 511] 65 tree24_1404 = true := by decide +kernel

def word24_1405 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 142, 228]
def tree24_1405 : Cert := .node [(16314,.node [(16213,.node [])]),(16370,.node []),(16372,.node []),(7930,.node []),(8122,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(8178,.node []),(8180,.node [(16186,.node [])]),(8184,.node []),(12218,.node [(16213,.node [])]),(12274,.node []),(12276,.node []),(14266,.node [(16116,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16340,.node []),(16356,.node [])]),(14321,.node [(15098,.node []),(15334,.node []),(16058,.node []),(16186,.node []),(16282,.node []),(16298,.node [])]),(14322,.node []),(14324,.node [(15098,.node []),(16058,.node []),(16186,.node []),(16282,.node []),(16298,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node [(16241,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15334,.node []),(15346,.node [(16213,.node [])]),(15348,.node [(16186,.node [])]),(15352,.node [(16213,.node [])]),(15795,.node []),(15798,.node []),(15802,.node [(16213,.node [])]),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16058,.node [(16213,.node [])]),(16114,.node []),(16116,.node []),(16186,.node [(16213,.node []),(16340,.node [])]),(16213,.node [(16282,.node []),(16298,.node []),(16306,.node []),(16312,.node [])]),(16229,.node [(16282,.node [])]),(16241,.node [(16282,.node [])]),(16242,.node []),(16244,.node [(16282,.node [])]),(16282,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16338,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1405 : Common74.tested7 word24_1405 [15596, 10078, 3005, 11627, 15003, 8071, 5751, 511] 66 tree24_1405 = true := by decide +kernel

def word24_1406 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 166, 204]
def tree24_1406 : Cert := .node [(16314,.node []),(8122,.node [(16213,.node [])]),(12026,.node []),(12218,.node []),(12274,.node []),(12276,.node [(15931,.node [])]),(12280,.node []),(14259,.node [(16092,.node [])]),(14266,.node []),(14291,.node [(15348,.node []),(15352,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node [(15965,.node []),(16217,.node [])]),(15290,.node [(16213,.node [])]),(15334,.node [(15965,.node []),(16217,.node [])]),(15346,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15348,.node [(15931,.node []),(15963,.node []),(16155,.node []),(16179,.node []),(16186,.node []),(16211,.node []),(16217,.node [])]),(15352,.node [(16179,.node []),(16211,.node []),(16213,.node [])]),(15567,.node []),(15795,.node [(15965,.node [])]),(15798,.node [(15963,.node []),(16217,.node [])]),(15802,.node [(16213,.node [])]),(15827,.node []),(15931,.node [(16340,.node [])]),(15963,.node [(16308,.node [])]),(15965,.node [(16306,.node [])]),(16058,.node [(16213,.node [])]),(16090,.node []),(16092,.node [(16179,.node [])]),(16155,.node []),(16179,.node []),(16186,.node []),(16205,.node []),(16211,.node []),(16213,.node []),(16217,.node []),(16282,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16332,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1406 : Common74.tested7 word24_1406 [15596, 10078, 3005, 7531, 15003, 12167, 5751, 511] 66 tree24_1406 = true := by decide +kernel

def word24_1407 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 172, 198]
def tree24_1407 : Cert := .node [(16376,.node []),(8184,.node []),(12026,.node []),(12218,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(14321,.node [(15334,.node []),(16298,.node [])]),(14328,.node [(15334,.node [])]),(15334,.node [(16217,.node [])]),(15348,.node []),(15352,.node []),(15610,.node []),(15798,.node []),(15802,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(15993,.node []),(16106,.node []),(16120,.node []),(16217,.node []),(16241,.node []),(16248,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16344,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1407 : Common74.tested7 word24_1407 [15596, 5982, 3005, 11627, 15003, 12167, 5751, 511] 66 tree24_1407 = true := by decide +kernel

def word24_1408 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 196, 46]
def tree24_1408 : Cert := .node [(8180,.node []),(12026,.node []),(12218,.node [(16213,.node []),(16241,.node [])]),(12274,.node []),(12280,.node []),(14321,.node [(16058,.node [(12109,.node [])])]),(15098,.node [(16213,.node [])]),(15286,.node [(16241,.node [(11471,.node [])])]),(15290,.node [(16213,.node []),(16241,.node [])]),(15346,.node [(16213,.node [])]),(15352,.node [(16213,.node [])]),(15857,.node []),(16058,.node [(16213,.node [])]),(16114,.node []),(16213,.node []),(16241,.node []),(16308,.node []),(16312,.node []),(16340,.node []),(16368,.node [])]
theorem cert24_1408 : Common74.tested7 word24_1408 [15596, 5982, 3005, 7531, 15003, 8071, 9847, 8703] 65 tree24_1408 = true := by decide +kernel

def word24_1409 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 196, 142]
def tree24_1409 : Cert := .node [(8180,.node []),(12026,.node []),(12218,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(12274,.node []),(12276,.node []),(12280,.node []),(14321,.node []),(14324,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1409 : Common74.tested7 word24_1409 [15596, 5982, 3005, 7531, 15003, 16263, 9847, 511] 65 tree24_1409 = true := by decide +kernel

def word24_1410 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 196, 166]
def tree24_1410 : Cert := .node [(8180,.node []),(12218,.node [(16213,.node [(13007,.node [])])]),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(16213,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1410 : Common74.tested7 word24_1410 [15596, 5982, 3005, 15723, 15003, 8071, 9847, 511] 65 tree24_1410 = true := by decide +kernel

def word24_1411 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 196, 170]
def tree24_1411 : Cert := .node [(16372,.node [(13007,.node []),(13995,.node [])]),(8180,.node []),(12274,.node []),(12276,.node []),(14324,.node []),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15857,.node []),(15860,.node []),(16114,.node []),(16116,.node []),(16229,.node []),(16244,.node []),(16308,.node []),(16340,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1411 : Common74.tested7 word24_1411 [15596, 5982, 11197, 7531, 15003, 8071, 9847, 511] 65 tree24_1411 = true := by decide +kernel

def word24_1412 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 196, 172]
def tree24_1412 : Cert := .node [(8180,.node []),(12280,.node []),(14321,.node [(15334,.node [(15422,.node []),(15917,.node [])])]),(15334,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(16241,.node []),(16308,.node []),(16312,.node []),(16368,.node [])]
theorem cert24_1412 : Common74.tested7 word24_1412 [15596, 14174, 3005, 7531, 15003, 8071, 9847, 511] 65 tree24_1412 = true := by decide +kernel

def word24_1413 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 194, 196, 174]
def tree24_1413 : Cert := .node [(16372,.node []),(8180,.node []),(12026,.node []),(12218,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(12274,.node []),(12276,.node []),(12280,.node []),(14321,.node [(15098,.node []),(15334,.node []),(16058,.node [])]),(14324,.node [(15098,.node []),(16058,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node [(16241,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15334,.node []),(15346,.node [(16213,.node [])]),(15348,.node []),(15352,.node [(16213,.node [])]),(15857,.node []),(15860,.node []),(16058,.node [(16213,.node [])]),(16114,.node []),(16116,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16308,.node []),(16312,.node []),(16340,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1413 : Common74.tested7 word24_1413 [15596, 5982, 3005, 7531, 15003, 8071, 9847, 511] 66 tree24_1413 = true := by decide +kernel

def word24_1414 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 196, 142, 226]
def tree24_1414 : Cert := .node [(16369,.node []),(16372,.node []),(8177,.node []),(8180,.node []),(12273,.node []),(12276,.node []),(14074,.node []),(14266,.node [(16101,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16353,.node []),(16356,.node [])]),(14321,.node [(15334,.node [])]),(14322,.node []),(14324,.node []),(14328,.node [(15334,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node [(16241,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15334,.node []),(15345,.node []),(15346,.node [(16213,.node [])]),(15348,.node []),(15352,.node [(16213,.node [])]),(15857,.node []),(15860,.node []),(16058,.node [(16213,.node [])]),(16085,.node []),(16101,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16340,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1414 : Common74.tested7 word24_1414 [15596, 3934, 9149, 11627, 15003, 8071, 5751, 511] 66 tree24_1414 = true := by decide +kernel

def word24_1415 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 196, 166, 202]
def tree24_1415 : Cert := .node [(12276,.node [(15931,.node [])]),(14266,.node [(16213,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node []),(15290,.node [(16213,.node [])]),(15334,.node []),(15346,.node [(16213,.node [])]),(15348,.node [(15931,.node [])]),(15352,.node [(16213,.node [])]),(15931,.node [(16340,.node [])]),(16058,.node [(16213,.node [])]),(16213,.node []),(16308,.node []),(16312,.node []),(16340,.node [])]
theorem cert24_1415 : Common74.tested7 word24_1415 [15596, 3934, 9149, 7531, 15003, 12167, 5751, 511] 66 tree24_1415 = true := by decide +kernel

def word24_1416 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 196, 170, 198]
def tree24_1416 : Cert := .node [(16372,.node []),(8180,.node []),(12273,.node []),(12276,.node []),(14074,.node []),(14266,.node [(16101,.node []),(16229,.node []),(16353,.node []),(16356,.node [])]),(14322,.node []),(14324,.node []),(14328,.node [(15334,.node [])]),(15098,.node []),(15286,.node []),(15290,.node [(16229,.node [])]),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15860,.node []),(16058,.node []),(16101,.node []),(16114,.node []),(16116,.node []),(16229,.node []),(16244,.node []),(16308,.node []),(16312,.node []),(16340,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1416 : Common74.tested7 word24_1416 [15596, 3934, 5053, 11627, 15003, 12167, 5751, 511] 66 tree24_1416 = true := by decide +kernel

def word24_1417 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 196, 200, 166]
def tree24_1417 : Cert := .node []
theorem cert24_1417 : Common74.tested7 word24_1417 [15596, 8030, 5053, 11627, 15003, 8071, 9847, 511] 65 tree24_1417 = true := by decide +kernel

def word24_1418 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 200, 166, 198]
def tree24_1418 : Cert := .node [(12274,.node []),(14259,.node []),(14266,.node []),(14291,.node []),(15346,.node []),(15567,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node []),(16179,.node []),(16211,.node []),(16298,.node []),(16306,.node []),(16338,.node [])]
theorem cert24_1418 : Common74.tested7 word24_1418 [15596, 3934, 3005, 13675, 15003, 12167, 5751, 511] 66 tree24_1418 = true := by decide +kernel

def word24_1419 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 148, 224, 142, 198]
def tree24_1419 : Cert := .node [(16369,.node []),(16370,.node []),(16372,.node []),(8177,.node [(15334,.node []),(16298,.node [])]),(8178,.node []),(8180,.node [(16298,.node [])]),(12211,.node []),(12243,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(14074,.node []),(14266,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15286,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15795,.node []),(15798,.node []),(15802,.node [(16213,.node [])]),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16213,.node [(16298,.node [])]),(16229,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1419 : Common74.tested7 word24_1419 [15596, 3934, 3005, 11627, 15003, 14215, 5751, 511] 66 tree24_1419 = true := by decide +kernel

def word24_1420 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 162, 196, 142, 212]
def tree24_1420 : Cert := .node [(16372,.node []),(7930,.node []),(8118,.node []),(8122,.node [(16229,.node [])]),(8166,.node []),(8178,.node []),(8180,.node []),(8184,.node []),(12276,.node []),(14074,.node [(15345,.node []),(15348,.node [])]),(14262,.node [(16353,.node [])]),(14266,.node [(16101,.node []),(16229,.node []),(16353,.node []),(16356,.node [])]),(14310,.node [(15345,.node []),(16312,.node [])]),(14322,.node []),(14324,.node []),(14328,.node []),(15345,.node [(15934,.node [])]),(15348,.node []),(15857,.node []),(15860,.node []),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16101,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16229,.node []),(16244,.node []),(16308,.node []),(16312,.node []),(16340,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1420 : Common74.tested7 word24_1420 [15596, 11102, 1981, 11627, 7835, 15239, 5751, 511] 66 tree24_1420 = true := by decide +kernel

def word24_1421 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 162, 196, 150, 204]
def tree24_1421 : Cert := .node [(7887,.node [(12276,.node [])]),(8118,.node [(16329,.node [])]),(8122,.node []),(12276,.node [(14031,.node [])]),(12280,.node []),(14031,.node [(15352,.node [])]),(14262,.node [(15827,.node []),(16329,.node [])]),(14266,.node [(15827,.node []),(16205,.node [])]),(15345,.node []),(15348,.node []),(15352,.node []),(15567,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node []),(16077,.node []),(16092,.node []),(16205,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16332,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1421 : Common74.tested7 word24_1421 [15596, 11102, 1981, 7531, 11931, 15239, 5751, 511] 66 tree24_1421 = true := by decide +kernel

def word24_1422 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 162, 196, 156, 198]
def tree24_1422 : Cert := .node [(16370,.node []),(16372,.node []),(7930,.node [(15798,.node [])]),(8122,.node [(16101,.node [])]),(8178,.node []),(8180,.node []),(8184,.node []),(12214,.node []),(12262,.node []),(12274,.node []),(12276,.node []),(14074,.node [(15798,.node [])]),(14266,.node [(15846,.node []),(16101,.node []),(16229,.node []),(16353,.node []),(16356,.node [])]),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15290,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15798,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16101,.node []),(16114,.node []),(16116,.node []),(16229,.node []),(16242,.node []),(16244,.node []),(16306,.node []),(16308,.node []),(16338,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1422 : Common74.tested7 word24_1422 [15596, 7006, 1981, 11627, 11931, 15239, 5751, 511] 66 tree24_1422 = true := by decide +kernel

def word24_1423 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 162, 196, 200, 150]
def tree24_1423 : Cert := .node [(11983,.node []),(12214,.node []),(12218,.node []),(15795,.node []),(15798,.node []),(15827,.node [])]
theorem cert24_1423 : Common74.tested7 word24_1423 [15596, 7006, 6077, 11627, 7835, 15239, 9847, 511] 65 tree24_1423 = true := by decide +kernel

def word24_1424 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 162, 196, 208, 142]
def tree24_1424 : Cert := .node [(12026,.node []),(12214,.node []),(12218,.node []),(12262,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(14322,.node []),(15345,.node []),(15857,.node []),(15860,.node []),(16030,.node []),(16054,.node []),(16101,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1424 : Common74.tested7 word24_1424 [15596, 7006, 6077, 7531, 11931, 15239, 9847, 511] 65 tree24_1424 = true := by decide +kernel

def word24_1425 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 164, 194, 142, 212]
def tree24_1425 : Cert := .node [(16358,.node []),(16372,.node []),(8166,.node []),(8180,.node []),(8184,.node []),(12262,.node []),(12276,.node []),(14310,.node [(15352,.node []),(16312,.node [])]),(14321,.node [(15098,.node []),(15334,.node []),(16174,.node []),(16270,.node []),(16294,.node []),(16298,.node [])]),(14324,.node [(15098,.node []),(16298,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node [(16241,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15334,.node []),(15346,.node [(16213,.node [])]),(15348,.node []),(15352,.node [(16213,.node [])]),(15795,.node []),(15798,.node []),(15802,.node [(16213,.node [])]),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16102,.node []),(16116,.node []),(16174,.node []),(16213,.node [(16298,.node [])]),(16229,.node []),(16230,.node []),(16241,.node [(16270,.node [])]),(16244,.node []),(16270,.node []),(16294,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1425 : Common74.tested7 word24_1425 [15596, 10078, 3005, 11627, 7835, 15239, 5751, 511] 66 tree24_1425 = true := by decide +kernel

def word24_1426 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 164, 194, 150, 204]
def tree24_1426 : Cert := .node [(12262,.node [(16217,.node [])]),(12276,.node [(15919,.node [])]),(12280,.node [(16167,.node []),(16199,.node [])]),(14031,.node [(15352,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node [(16217,.node [])]),(15290,.node [(16205,.node []),(16213,.node [])]),(15334,.node [(16217,.node [])]),(15346,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15348,.node [(16217,.node [])]),(15352,.node [(16143,.node []),(16167,.node []),(16199,.node []),(16213,.node [])]),(15567,.node []),(15795,.node [(15965,.node [])]),(15798,.node [(16217,.node [])]),(15802,.node [(16213,.node [])]),(15827,.node []),(15919,.node []),(15951,.node []),(15965,.node []),(16078,.node []),(16092,.node []),(16143,.node []),(16167,.node [(16344,.node [])]),(16174,.node []),(16199,.node [(16312,.node [])]),(16205,.node []),(16213,.node [(16298,.node [])]),(16217,.node [(16294,.node [])]),(16270,.node []),(16294,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16332,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1426 : Common74.tested7 word24_1426 [15596, 10078, 3005, 7531, 11931, 15239, 5751, 511] 66 tree24_1426 = true := by decide +kernel

def word24_1427 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 164, 194, 156, 198]
def tree24_1427 : Cert := .node [(8184,.node []),(12262,.node []),(12276,.node []),(14321,.node []),(14328,.node []),(15098,.node []),(15290,.node [(16241,.node [])]),(15346,.node []),(15348,.node []),(15352,.node []),(15798,.node []),(15857,.node []),(15858,.node []),(16241,.node []),(16308,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1427 : Common74.tested7 word24_1427 [15596, 5982, 3005, 11627, 11931, 15239, 5751, 511] 66 tree24_1427 = true := by decide +kernel

def word24_1428 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 164, 194, 208, 142]
def tree24_1428 : Cert := .node [(12262,.node []),(12276,.node []),(12280,.node []),(14321,.node []),(15346,.node []),(15858,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1428 : Common74.tested7 word24_1428 [15596, 5982, 7101, 7531, 11931, 15239, 9847, 511] 65 tree24_1428 = true := by decide +kernel

def word24_1429 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 164, 200, 150, 198]
def tree24_1429 : Cert := .node [(14031,.node []),(15346,.node []),(15567,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node []),(15919,.node []),(15951,.node []),(16078,.node []),(16298,.node [])]
theorem cert24_1429 : Common74.tested7 word24_1429 [15596, 3934, 3005, 13675, 11931, 15239, 5751, 511] 66 tree24_1429 = true := by decide +kernel

def word24_1430 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 164, 208, 142, 198]
def tree24_1430 : Cert := .node [(16369,.node []),(8177,.node [(15098,.node [])]),(12273,.node []),(14310,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15290,.node []),(15345,.node []),(15346,.node []),(15352,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16116,.node []),(16241,.node []),(16298,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1430 : Common74.tested7 word24_1430 [15596, 3934, 3005, 11627, 13979, 15239, 5751, 511] 66 tree24_1430 = true := by decide +kernel

def word24_1431 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 176, 194, 196, 142]
def tree24_1431 : Cert := .node [(8166,.node []),(8178,.node []),(12262,.node []),(12274,.node []),(14266,.node [(16229,.node [])]),(14310,.node []),(14321,.node []),(14322,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1431 : Common74.tested7 word24_1431 [15596, 5982, 4029, 7531, 15003, 15239, 9847, 511] 65 tree24_1431 = true := by decide +kernel

def part24_065 : List (List Nat) := [word24_1402,word24_1403,word24_1404,word24_1405,word24_1406,word24_1407,word24_1408,word24_1409,word24_1410,word24_1411,word24_1412,word24_1413,word24_1414,word24_1415,word24_1416,word24_1417,word24_1418,word24_1419,word24_1420,word24_1421,word24_1422,word24_1423,word24_1424,word24_1425,word24_1426,word24_1427,word24_1428,word24_1429,word24_1430,word24_1431]
theorem done24_065 (U : List Nat) (h : U ∈ part24_065) : fastFinish U = false := by
  simp only [part24_065,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1402
  · exact Common74.sound _ _ _ _ cert24_1403
  · exact Common74.sound _ _ _ _ cert24_1404
  · exact Common74.sound _ _ _ _ cert24_1405
  · exact Common74.sound _ _ _ _ cert24_1406
  · exact Common74.sound _ _ _ _ cert24_1407
  · exact Common74.sound _ _ _ _ cert24_1408
  · exact Common74.sound _ _ _ _ cert24_1409
  · exact Common74.sound _ _ _ _ cert24_1410
  · exact Common74.sound _ _ _ _ cert24_1411
  · exact Common74.sound _ _ _ _ cert24_1412
  · exact Common74.sound _ _ _ _ cert24_1413
  · exact Common74.sound _ _ _ _ cert24_1414
  · exact Common74.sound _ _ _ _ cert24_1415
  · exact Common74.sound _ _ _ _ cert24_1416
  · exact Common74.sound _ _ _ _ cert24_1417
  · exact Common74.sound _ _ _ _ cert24_1418
  · exact Common74.sound _ _ _ _ cert24_1419
  · exact Common74.sound _ _ _ _ cert24_1420
  · exact Common74.sound _ _ _ _ cert24_1421
  · exact Common74.sound _ _ _ _ cert24_1422
  · exact Common74.sound _ _ _ _ cert24_1423
  · exact Common74.sound _ _ _ _ cert24_1424
  · exact Common74.sound _ _ _ _ cert24_1425
  · exact Common74.sound _ _ _ _ cert24_1426
  · exact Common74.sound _ _ _ _ cert24_1427
  · exact Common74.sound _ _ _ _ cert24_1428
  · exact Common74.sound _ _ _ _ cert24_1429
  · exact Common74.sound _ _ _ _ cert24_1430
  · exact Common74.sound _ _ _ _ cert24_1431
end Phase75
#print axioms Phase75.done24_065
