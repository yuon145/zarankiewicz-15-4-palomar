module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1432 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 176, 196, 142, 198]
def tree24_1432 : Cert := .node [(8122,.node [(16229,.node [])]),(8166,.node []),(8177,.node [(16174,.node [])]),(8178,.node []),(12218,.node []),(12262,.node []),(12273,.node []),(12274,.node []),(14074,.node []),(14266,.node [(16229,.node [])]),(14310,.node []),(14321,.node [(16174,.node [])]),(14322,.node []),(14328,.node []),(16174,.node []),(16186,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1432 : Common74.tested7 word24_1432 [15596, 3934, 1981, 11627, 15003, 15239, 5751, 511] 66 tree24_1432 = true := by decide +kernel

def word24_1433 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 194, 196, 142, 180]
def tree24_1433 : Cert := .node [(12214,.node []),(12218,.node [(16213,.node [])]),(12262,.node []),(12274,.node []),(12276,.node []),(14074,.node []),(14262,.node [(16241,.node [])]),(14266,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(14310,.node []),(14322,.node []),(14324,.node [(16186,.node [])]),(14328,.node [(16182,.node [])]),(15286,.node [(16241,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15334,.node []),(15345,.node [(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node [])]),(15346,.node []),(15348,.node [(16186,.node [])]),(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node []),(16213,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16242,.node []),(16244,.node [])]
theorem cert24_1433 : Common74.tested7 word24_1433 [15596, 11102, 1981, 11627, 7835, 8071, 12919, 511] 66 tree24_1433 = true := by decide +kernel

def word24_1434 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 194, 196, 150, 172]
def tree24_1434 : Cert := .node [(16358,.node []),(16372,.node []),(16376,.node []),(7930,.node []),(8118,.node []),(8122,.node []),(8166,.node []),(8178,.node []),(8180,.node []),(8184,.node []),(12262,.node [(15345,.node []),(15352,.node []),(16217,.node [])]),(12276,.node []),(12280,.node [(15334,.node [])]),(14310,.node [(16217,.node [])]),(14324,.node []),(14328,.node [(15055,.node [])]),(15055,.node [(15857,.node []),(15858,.node []),(16241,.node []),(16368,.node [])]),(15334,.node [(16217,.node []),(16312,.node []),(16344,.node [])]),(15345,.node [(16078,.node []),(16174,.node []),(16270,.node []),(16294,.node []),(16298,.node []),(16326,.node []),(16332,.node [])]),(15348,.node [(16298,.node [])]),(15352,.node [(16294,.node []),(16326,.node [])]),(15610,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16078,.node []),(16092,.node []),(16102,.node []),(16106,.node []),(16116,.node []),(16120,.node []),(16174,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node []),(16270,.node []),(16294,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16332,.node []),(16340,.node []),(16344,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1434 : Common74.tested7 word24_1434 [15596, 11102, 1981, 7531, 11931, 8071, 12919, 511] 66 tree24_1434 = true := by decide +kernel

def word24_1435 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 194, 196, 156, 166]
def tree24_1435 : Cert := .node [(16370,.node []),(16372,.node []),(7930,.node []),(8122,.node []),(8178,.node []),(8180,.node []),(8184,.node []),(12214,.node []),(12262,.node []),(12274,.node []),(12276,.node [(15315,.node [])]),(14074,.node [(15798,.node [])]),(14266,.node [(15846,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node [(15798,.node []),(16308,.node [])]),(15283,.node [(16116,.node [])]),(15290,.node [(16116,.node [])]),(15315,.node [(15860,.node [])]),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15798,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16114,.node []),(16116,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16306,.node []),(16308,.node []),(16338,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1435 : Common74.tested7 word24_1435 [15596, 7006, 1981, 11627, 11931, 8071, 12919, 511] 66 tree24_1435 = true := by decide +kernel

def word24_1436 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 196, 200, 150, 166]
def tree24_1436 : Cert := .node [(14031,.node []),(14259,.node []),(14262,.node []),(14266,.node []),(14291,.node []),(15567,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node [])]
theorem cert24_1436 : Common74.tested7 word24_1436 [15596, 3934, 3005, 13675, 11931, 8071, 12919, 511] 66 tree24_1436 = true := by decide +kernel

def word24_1437 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 137, 196, 208, 142, 166]
def tree24_1437 : Cert := .node [(16369,.node []),(8177,.node [(15098,.node []),(15934,.node [])]),(12273,.node [(16030,.node [])]),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15290,.node [(16101,.node [])]),(15345,.node []),(15346,.node []),(15352,.node []),(15857,.node []),(15860,.node []),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16241,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1437 : Common74.tested7 word24_1437 [15596, 3934, 3005, 11627, 13979, 8071, 12919, 511] 66 tree24_1437 = true := by decide +kernel

def word24_1438 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 162, 196]
def tree24_1438 : Cert := .node [(8178,.node [(13519,.node []),(15565,.node []),(15693,.node []),(15817,.node []),(15820,.node [])]),(15610,.node [(11249,.node []),(11252,.node []),(15316,.node [])]),(15860,.node [(11002,.node []),(14138,.node []),(14543,.node [])]),(15864,.node []),(15994,.node []),(16248,.node [(13747,.node []),(13750,.node []),(13779,.node [])])]
theorem cert24_1438 : Common74.tested7 word24_1438 [14060, 11614, 7101, 14699, 13979, 12167, 7799, 511] 64 tree24_1438 = true := by decide +kernel

def word24_1439 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 164, 198]
def tree24_1439 : Cert := .node [(8177,.node []),(8184,.node []),(15283,.node []),(15286,.node [(16217,.node [])]),(15290,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15864,.node []),(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1439 : Common74.tested7 word24_1439 [14060, 7518, 3005, 14699, 13979, 12167, 7799, 511] 65 tree24_1439 = true := by decide +kernel

def word24_1440 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 196, 102]
def tree24_1440 : Cert := .node [(12218,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(15345,.node []),(15348,.node []),(15857,.node []),(15860,.node []),(16217,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1440 : Common74.tested7 word24_1440 [14060, 7518, 3005, 14699, 13979, 8071, 3703, 8703] 65 tree24_1440 = true := by decide +kernel

def word24_1441 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 196, 166]
def tree24_1441 : Cert := .node [(12026,.node []),(12218,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(15098,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1441 : Common74.tested7 word24_1441 [14060, 7518, 3005, 14699, 13979, 8071, 11895, 511] 65 tree24_1441 = true := by decide +kernel

def word24_1442 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 196, 198]
def tree24_1442 : Cert := .node []
theorem cert24_1442 : Common74.tested7 word24_1442 [14060, 7518, 3005, 14699, 13979, 16263, 3703, 511] 65 tree24_1442 = true := by decide +kernel

def word24_1443 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 196, 226]
def tree24_1443 : Cert := .node [(12273,.node []),(12274,.node []),(12276,.node []),(15345,.node []),(15348,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1443 : Common74.tested7 word24_1443 [14060, 7518, 11197, 14699, 13979, 8071, 3703, 511] 65 tree24_1443 = true := by decide +kernel

def word24_1444 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 196, 230]
def tree24_1444 : Cert := .node [(12026,.node []),(12218,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(15098,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1444 : Common74.tested7 word24_1444 [14060, 7518, 3005, 14699, 13979, 8071, 3703, 511] 66 tree24_1444 = true := by decide +kernel

def word24_1445 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 198, 228]
def tree24_1445 : Cert := .node [(12026,.node []),(12218,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(15098,.node [(15795,.node [])]),(15283,.node [(15610,.node []),(16236,.node [])]),(15286,.node [(15610,.node []),(16217,.node [])]),(15290,.node []),(15315,.node [(15996,.node [])]),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15610,.node []),(15795,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15802,.node [(16241,.node []),(16244,.node [])]),(15827,.node []),(15857,.node [(16186,.node [])]),(15858,.node []),(15860,.node [(16186,.node [])]),(15864,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16186,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1445 : Common74.tested7 word24_1445 [14060, 11614, 3005, 14699, 13979, 8071, 3703, 511] 66 tree24_1445 = true := by decide +kernel

def word24_1446 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 145, 224, 198]
def tree24_1446 : Cert := .node [(8177,.node []),(8178,.node []),(8180,.node []),(15283,.node [(15610,.node [])]),(15286,.node [(15610,.node [])]),(15315,.node [(15996,.node [(13750,.node [])])]),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15610,.node []),(15795,.node [(15996,.node [])]),(15827,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16241,.node []),(16242,.node []),(16244,.node [])]
theorem cert24_1446 : Common74.tested7 word24_1446 [14060, 7518, 7101, 14699, 13979, 12167, 3703, 511] 65 tree24_1446 = true := by decide +kernel

def word24_1447 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 86]
def tree24_1447 : Cert := .node [(12262,.node []),(12276,.node []),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(16205,.node []),(16229,.node []),(16230,.node []),(16244,.node [])]
theorem cert24_1447 : Common74.tested7 word24_1447 [14060, 7518, 3005, 14699, 7835, 14215, 3703, 8703] 65 tree24_1447 = true := by decide +kernel

def word24_1448 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 150]
def tree24_1448 : Cert := .node [(12280,.node []),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(16248,.node [])]
theorem cert24_1448 : Common74.tested7 word24_1448 [14060, 7518, 3005, 14699, 7835, 14215, 11895, 511] 65 tree24_1448 = true := by decide +kernel

def word24_1449 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 198]
def tree24_1449 : Cert := .node []
theorem cert24_1449 : Common74.tested7 word24_1449 [14060, 7518, 3005, 14699, 16027, 14215, 3703, 511] 65 tree24_1449 = true := by decide +kernel

def word24_1450 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 208]
def tree24_1450 : Cert := .node [(15857,.node [(4070,.node []),(9978,.node []),(11002,.node []),(11471,.node []),(11886,.node []),(12010,.node [])])]
theorem cert24_1450 : Common74.tested7 word24_1450 [14060, 15710, 11197, 14699, 7835, 14215, 3703, 511] 64 tree24_1450 = true := by decide +kernel

def word24_1451 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 210]
def tree24_1451 : Cert := .node [(12280,.node []),(15346,.node []),(15352,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15981,.node []),(15996,.node []),(16205,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1451 : Common74.tested7 word24_1451 [14060, 7518, 11197, 14699, 7835, 14215, 3703, 511] 65 tree24_1451 = true := by decide +kernel

def word24_1452 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 212]
def tree24_1452 : Cert := .node [(12262,.node []),(12276,.node []),(12280,.node []),(15348,.node []),(15857,.node [])]
theorem cert24_1452 : Common74.tested7 word24_1452 [14060, 15710, 3005, 14699, 7835, 14215, 3703, 511] 65 tree24_1452 = true := by decide +kernel

def word24_1453 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 196, 214]
def tree24_1453 : Cert := .node [(12262,.node [(15352,.node []),(15857,.node []),(15864,.node [])]),(12276,.node []),(12280,.node [(15334,.node []),(15846,.node [])]),(15286,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15981,.node []),(15996,.node []),(16205,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1453 : Common74.tested7 word24_1453 [14060, 7518, 3005, 14699, 7835, 14215, 3703, 511] 66 tree24_1453 = true := by decide +kernel

def word24_1454 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 198, 212]
def tree24_1454 : Cert := .node [(12262,.node []),(12276,.node []),(12280,.node []),(15055,.node [(15857,.node [])]),(15098,.node []),(15286,.node []),(15290,.node [(16229,.node [])]),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15567,.node []),(15846,.node []),(15857,.node [(16174,.node [])]),(15860,.node []),(15864,.node []),(15981,.node []),(15982,.node []),(15996,.node []),(16174,.node []),(16205,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1454 : Common74.tested7 word24_1454 [14060, 11614, 3005, 14699, 7835, 14215, 3703, 511] 66 tree24_1454 = true := by decide +kernel

def word24_1455 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 161, 208, 198]
def tree24_1455 : Cert := .node [(15098,.node []),(15346,.node []),(15567,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(15981,.node []),(15982,.node []),(15996,.node []),(16229,.node []),(16230,.node []),(16244,.node [])]
theorem cert24_1455 : Common74.tested7 word24_1455 [14060, 7518, 7101, 14699, 11931, 14215, 3703, 511] 65 tree24_1455 = true := by decide +kernel

def word24_1456 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 196, 149]
def tree24_1456 : Cert := .node [(12274,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15994,.node []),(16205,.node []),(16248,.node [])]
theorem cert24_1456 : Common74.tested7 word24_1456 [7916, 13662, 3005, 14699, 7835, 14215, 11895, 511] 65 tree24_1456 = true := by decide +kernel

def word24_1457 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 196, 208]
def tree24_1457 : Cert := .node [(12274,.node [(7375,.node []),(11471,.node []),(15825,.node [])]),(15857,.node [(7994,.node [(11471,.node [])]),(8013,.node [(9978,.node [])]),(9978,.node []),(11471,.node []),(12242,.node [])])]
theorem cert24_1457 : Common74.tested7 word24_1457 [16108, 13662, 11197, 14699, 7835, 14215, 3703, 511] 64 tree24_1457 = true := by decide +kernel

def word24_1458 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 196, 209]
def tree24_1458 : Cert := .node [(12274,.node [(15567,.node [])]),(15567,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15994,.node []),(16205,.node []),(16248,.node [])]
theorem cert24_1458 : Common74.tested7 word24_1458 [7916, 13662, 11197, 14699, 7835, 14215, 3703, 511] 65 tree24_1458 = true := by decide +kernel

def word24_1459 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 196, 212]
def tree24_1459 : Cert := .node [(12274,.node []),(15857,.node [])]
theorem cert24_1459 : Common74.tested7 word24_1459 [16108, 13662, 3005, 14699, 7835, 14215, 3703, 511] 65 tree24_1459 = true := by decide +kernel

def word24_1460 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 196, 213]
def tree24_1460 : Cert := .node [(12274,.node [(15567,.node [])]),(15567,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15994,.node []),(16205,.node []),(16248,.node [])]
theorem cert24_1460 : Common74.tested7 word24_1460 [7916, 13662, 3005, 14699, 7835, 14215, 3703, 511] 66 tree24_1460 = true := by decide +kernel

def word24_1461 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 197, 212]
def tree24_1461 : Cert := .node [(8178,.node []),(12274,.node [(15567,.node [])]),(14074,.node [(15857,.node []),(15860,.node [])]),(14321,.node [(15610,.node [])]),(14324,.node [(15610,.node [])]),(14328,.node []),(15567,.node [(16368,.node [])]),(15610,.node [(16340,.node [])]),(15857,.node []),(15860,.node []),(15864,.node []),(15994,.node []),(16114,.node []),(16205,.node []),(16248,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1461 : Common74.tested7 word24_1461 [12012, 13662, 3005, 14699, 7835, 14215, 3703, 511] 66 tree24_1461 = true := by decide +kernel

def part24_066 : List (List Nat) := [word24_1432,word24_1433,word24_1434,word24_1435,word24_1436,word24_1437,word24_1438,word24_1439,word24_1440,word24_1441,word24_1442,word24_1443,word24_1444,word24_1445,word24_1446,word24_1447,word24_1448,word24_1449,word24_1450,word24_1451,word24_1452,word24_1453,word24_1454,word24_1455,word24_1456,word24_1457,word24_1458,word24_1459,word24_1460,word24_1461]
theorem done24_066 (U : List Nat) (h : U ∈ part24_066) : fastFinish U = false := by
  simp only [part24_066,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1432
  · exact Common74.sound _ _ _ _ cert24_1433
  · exact Common74.sound _ _ _ _ cert24_1434
  · exact Common74.sound _ _ _ _ cert24_1435
  · exact Common74.sound _ _ _ _ cert24_1436
  · exact Common74.sound _ _ _ _ cert24_1437
  · exact Common74.sound _ _ _ _ cert24_1438
  · exact Common74.sound _ _ _ _ cert24_1439
  · exact Common74.sound _ _ _ _ cert24_1440
  · exact Common74.sound _ _ _ _ cert24_1441
  · exact Common74.sound _ _ _ _ cert24_1442
  · exact Common74.sound _ _ _ _ cert24_1443
  · exact Common74.sound _ _ _ _ cert24_1444
  · exact Common74.sound _ _ _ _ cert24_1445
  · exact Common74.sound _ _ _ _ cert24_1446
  · exact Common74.sound _ _ _ _ cert24_1447
  · exact Common74.sound _ _ _ _ cert24_1448
  · exact Common74.sound _ _ _ _ cert24_1449
  · exact Common74.sound _ _ _ _ cert24_1450
  · exact Common74.sound _ _ _ _ cert24_1451
  · exact Common74.sound _ _ _ _ cert24_1452
  · exact Common74.sound _ _ _ _ cert24_1453
  · exact Common74.sound _ _ _ _ cert24_1454
  · exact Common74.sound _ _ _ _ cert24_1455
  · exact Common74.sound _ _ _ _ cert24_1456
  · exact Common74.sound _ _ _ _ cert24_1457
  · exact Common74.sound _ _ _ _ cert24_1458
  · exact Common74.sound _ _ _ _ cert24_1459
  · exact Common74.sound _ _ _ _ cert24_1460
  · exact Common74.sound _ _ _ _ cert24_1461
end Phase75
#print axioms Phase75.done24_066
