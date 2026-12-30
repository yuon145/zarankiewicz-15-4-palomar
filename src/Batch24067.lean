module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1462 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 162, 208, 197]
def tree24_1462 : Cert := .node [(8178,.node [(15567,.node [])]),(12274,.node []),(14074,.node [(15857,.node [(12109,.node [])]),(15860,.node [])]),(14321,.node []),(14328,.node []),(15567,.node [(16368,.node [])]),(15857,.node []),(15860,.node []),(16114,.node []),(16205,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1462 : Common74.tested7 word24_1462 [7916, 13662, 7101, 14699, 11931, 14215, 3703, 511] 65 tree24_1462 = true := by decide +kernel

def word24_1463 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 195, 212]
def tree24_1463 : Cert := .node [(8184,.node []),(12273,.node []),(14074,.node [(15857,.node [])]),(14262,.node [(16241,.node [])]),(14266,.node [(16241,.node [])]),(14310,.node [(15857,.node [])]),(14322,.node []),(14324,.node []),(14328,.node []),(15286,.node [(16241,.node [])]),(15290,.node [(16241,.node [])]),(15334,.node []),(15346,.node []),(15348,.node []),(15857,.node [(16174,.node []),(16270,.node []),(16294,.node []),(16298,.node [])]),(16174,.node []),(16241,.node [(16270,.node [])]),(16270,.node []),(16294,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1463 : Common74.tested7 word24_1463 [12012, 11614, 5053, 14699, 7835, 14215, 3703, 511] 66 tree24_1463 = true := by decide +kernel

def word24_1464 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 197, 210]
def tree24_1464 : Cert := .node [(16369,.node []),(16376,.node []),(8177,.node []),(8184,.node []),(12273,.node []),(12280,.node []),(14074,.node [(15857,.node [])]),(14266,.node [(16241,.node [])]),(14321,.node []),(14322,.node [(16217,.node [])]),(14328,.node []),(15283,.node [(16248,.node [])]),(15315,.node [(16120,.node [])]),(15345,.node []),(15346,.node []),(15352,.node []),(15857,.node []),(15864,.node []),(15993,.node []),(16105,.node []),(16113,.node []),(16120,.node []),(16217,.node []),(16241,.node []),(16248,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1464 : Common74.tested7 word24_1464 [12012, 7518, 9149, 14699, 7835, 14215, 3703, 511] 66 tree24_1464 = true := by decide +kernel

def word24_1465 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 198, 209]
def tree24_1465 : Cert := .node [(12273,.node []),(12280,.node []),(15055,.node [(15857,.node []),(16241,.node [])]),(15098,.node []),(15283,.node [(16248,.node [])]),(15286,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15290,.node [(16241,.node [])]),(15315,.node []),(15334,.node []),(15345,.node [(16174,.node [])]),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node [(16174,.node [])]),(15864,.node []),(15993,.node []),(16174,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1465 : Common74.tested7 word24_1465 [7916, 11614, 9149, 14699, 7835, 14215, 3703, 511] 66 tree24_1465 = true := by decide +kernel

def word24_1466 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 208, 195]
def tree24_1466 : Cert := .node [(8177,.node []),(12280,.node []),(14074,.node []),(14266,.node []),(14322,.node []),(14328,.node []),(15290,.node []),(15346,.node []),(16174,.node []),(16298,.node []),(16312,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1466 : Common74.tested7 word24_1466 [7916, 7518, 13245, 14699, 11931, 14215, 3703, 511] 65 tree24_1466 = true := by decide +kernel

def word24_1467 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 208, 197]
def tree24_1467 : Cert := .node [(16369,.node [(13562,.node []),(13886,.node [])]),(8177,.node []),(12273,.node []),(12280,.node []),(14074,.node [(15857,.node [])]),(14321,.node []),(14328,.node []),(15345,.node []),(15857,.node []),(16113,.node []),(16241,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1467 : Common74.tested7 word24_1467 [7916, 15710, 5053, 14699, 11931, 14215, 3703, 511] 65 tree24_1467 = true := by decide +kernel

def word24_1468 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 208, 198]
def tree24_1468 : Cert := .node [(8177,.node []),(15283,.node []),(15290,.node []),(15315,.node []),(15345,.node []),(15346,.node []),(15857,.node []),(16174,.node []),(16241,.node [])]
theorem cert24_1468 : Common74.tested7 word24_1468 [16108, 7518, 5053, 14699, 11931, 14215, 3703, 511] 65 tree24_1468 = true := by decide +kernel

def word24_1469 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 164, 208, 199]
def tree24_1469 : Cert := .node [(16369,.node []),(8177,.node []),(12273,.node []),(12280,.node [(15315,.node [])]),(14074,.node [(15857,.node [])]),(14266,.node [(16241,.node [])]),(14321,.node [(16174,.node [])]),(14322,.node []),(14328,.node []),(15283,.node []),(15290,.node [(16241,.node [])]),(15315,.node []),(15345,.node [(16174,.node [])]),(15346,.node []),(15857,.node [(16174,.node []),(16298,.node [])]),(16113,.node []),(16174,.node [(16337,.node [])]),(16241,.node []),(16298,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1469 : Common74.tested7 word24_1469 [7916, 7518, 5053, 14699, 11931, 14215, 3703, 511] 66 tree24_1469 = true := by decide +kernel

def word24_1470 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 176, 196, 195]
def tree24_1470 : Cert := .node [(12026,.node []),(12218,.node []),(12274,.node []),(12280,.node []),(15290,.node []),(15346,.node []),(15798,.node []),(15802,.node []),(15857,.node []),(15858,.node []),(16186,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1470 : Common74.tested7 word24_1470 [7916, 7518, 11197, 14699, 13979, 14215, 3703, 511] 65 tree24_1470 = true := by decide +kernel

def word24_1471 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 176, 196, 198]
def tree24_1471 : Cert := .node []
theorem cert24_1471 : Common74.tested7 word24_1471 [16108, 7518, 3005, 14699, 13979, 14215, 3703, 511] 65 tree24_1471 = true := by decide +kernel

def word24_1472 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 176, 196, 199]
def tree24_1472 : Cert := .node [(12026,.node []),(12218,.node []),(12273,.node []),(12274,.node []),(12280,.node []),(15290,.node []),(15345,.node []),(15346,.node []),(15798,.node [(16241,.node [])]),(15802,.node [(16241,.node [])]),(15857,.node [(16186,.node [])]),(15858,.node []),(16186,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1472 : Common74.tested7 word24_1472 [7916, 7518, 3005, 14699, 13979, 14215, 3703, 511] 66 tree24_1472 = true := by decide +kernel

def word24_1473 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 176, 197, 198]
def tree24_1473 : Cert := .node [(7930,.node []),(8122,.node []),(8177,.node []),(8178,.node []),(8184,.node []),(15098,.node []),(15290,.node []),(15345,.node []),(15346,.node []),(15352,.node []),(15610,.node []),(15798,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15802,.node [(16241,.node [])]),(15857,.node [(16186,.node [])]),(15858,.node []),(15864,.node []),(15993,.node []),(15994,.node []),(16186,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16248,.node [])]
theorem cert24_1473 : Common74.tested7 word24_1473 [12012, 7518, 3005, 14699, 13979, 14215, 3703, 511] 66 tree24_1473 = true := by decide +kernel

def word24_1474 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 149, 226]
def tree24_1474 : Cert := .node [(14321,.node []),(14322,.node [(16205,.node [])]),(14324,.node []),(15345,.node []),(15348,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1474 : Common74.tested7 word24_1474 [12012, 7518, 9149, 14699, 11931, 8071, 5751, 511] 66 tree24_1474 = true := by decide +kernel

def word24_1475 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 150, 225]
def tree24_1475 : Cert := .node [(14074,.node []),(14266,.node [(15334,.node []),(15846,.node [])]),(14321,.node []),(14322,.node []),(14328,.node [(15827,.node [])]),(15283,.node [(16248,.node [])]),(15286,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15315,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15795,.node []),(15798,.node []),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16248,.node [])]
theorem cert24_1475 : Common74.tested7 word24_1475 [7916, 11614, 9149, 14699, 11931, 8071, 5751, 511] 66 tree24_1475 = true := by decide +kernel

def word24_1476 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 163, 212]
def tree24_1476 : Cert := .node [(14074,.node [(15857,.node [])]),(14262,.node []),(14266,.node []),(14310,.node [(15857,.node [])]),(14322,.node []),(14324,.node []),(14328,.node []),(15348,.node []),(15857,.node [])]
theorem cert24_1476 : Common74.tested7 word24_1476 [12012, 11614, 5053, 14699, 7835, 12167, 5751, 511] 66 tree24_1476 = true := by decide +kernel

def word24_1477 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 165, 210]
def tree24_1477 : Cert := .node [(14321,.node [(15846,.node [])]),(14328,.node [(15846,.node [])]),(15283,.node [(15981,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15315,.node [(15981,.node []),(15996,.node [])]),(15345,.node []),(15346,.node [(15965,.node [])]),(15352,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1477 : Common74.tested7 word24_1477 [12012, 7518, 9149, 14699, 7835, 12167, 5751, 511] 66 tree24_1477 = true := by decide +kernel

def word24_1478 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 166, 209]
def tree24_1478 : Cert := .node [(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14321,.node [(15567,.node [])]),(14322,.node [(15055,.node []),(15567,.node [])]),(14324,.node []),(14328,.node []),(15055,.node [(15857,.node []),(15860,.node []),(16241,.node [])]),(15098,.node [(16213,.node [])]),(15345,.node [(15567,.node []),(15934,.node [])]),(15348,.node [(15567,.node [])]),(15352,.node []),(15567,.node [(16241,.node [])]),(15610,.node [(16213,.node [])]),(15857,.node [(15934,.node [])]),(15860,.node []),(15864,.node []),(15934,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1478 : Common74.tested7 word24_1478 [7916, 11614, 9149, 14699, 7835, 12167, 5751, 511] 66 tree24_1478 = true := by decide +kernel

def word24_1479 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 177, 198]
def tree24_1479 : Cert := .node []
theorem cert24_1479 : Common74.tested7 word24_1479 [12012, 7518, 5053, 14699, 11931, 12167, 5751, 511] 66 tree24_1479 = true := by decide +kernel

def word24_1480 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 180, 195]
def tree24_1480 : Cert := .node [(14074,.node []),(14262,.node []),(14266,.node []),(14322,.node []),(14328,.node []),(15286,.node [(16241,.node [])]),(15290,.node [(16241,.node [])]),(15334,.node []),(15346,.node []),(15348,.node [(16186,.node [])]),(15798,.node [(16241,.node [])]),(15802,.node [(16241,.node [])]),(15857,.node [(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node [])]),(15858,.node []),(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1480 : Common74.tested7 word24_1480 [7916, 7518, 9149, 14699, 11931, 12167, 5751, 511] 66 tree24_1480 = true := by decide +kernel

def word24_1481 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 208, 163]
def tree24_1481 : Cert := .node [(14074,.node [(15857,.node [(12109,.node [])])]),(14266,.node []),(14322,.node []),(14328,.node []),(15857,.node [])]
theorem cert24_1481 : Common74.tested7 word24_1481 [7916, 7518, 13245, 14699, 11931, 8071, 9847, 511] 65 tree24_1481 = true := by decide +kernel

def word24_1482 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 208, 165]
def tree24_1482 : Cert := .node [(14321,.node []),(14328,.node []),(15345,.node []),(15857,.node []),(16241,.node [])]
theorem cert24_1482 : Common74.tested7 word24_1482 [7916, 15710, 5053, 14699, 11931, 8071, 9847, 511] 65 tree24_1482 = true := by decide +kernel

def word24_1483 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 208, 166]
def tree24_1483 : Cert := .node [(14074,.node []),(14266,.node []),(14321,.node []),(14322,.node []),(14328,.node []),(15345,.node []),(15857,.node []),(16241,.node [])]
theorem cert24_1483 : Common74.tested7 word24_1483 [16108, 7518, 5053, 14699, 11931, 8071, 9847, 511] 65 tree24_1483 = true := by decide +kernel

def word24_1484 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 196, 208, 167]
def tree24_1484 : Cert := .node [(14074,.node [(15857,.node [])]),(14266,.node []),(14321,.node []),(14322,.node []),(14328,.node []),(15345,.node []),(15857,.node []),(16241,.node [])]
theorem cert24_1484 : Common74.tested7 word24_1484 [7916, 7518, 5053, 14699, 11931, 8071, 9847, 511] 66 tree24_1484 = true := by decide +kernel

def word24_1485 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 208, 165, 198]
def tree24_1485 : Cert := .node [(8177,.node [(15567,.node []),(16174,.node [])]),(8184,.node []),(15098,.node [(16213,.node [])]),(15283,.node [(15981,.node []),(15982,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15290,.node [(15965,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15315,.node [(15981,.node []),(15996,.node [])]),(15345,.node [(15567,.node []),(16174,.node [])]),(15346,.node [(15965,.node [])]),(15352,.node []),(15567,.node [(16241,.node [])]),(15846,.node []),(15857,.node [(16174,.node [])]),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16174,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1485 : Common74.tested7 word24_1485 [12012, 7518, 3005, 14699, 13979, 12167, 5751, 511] 66 tree24_1485 = true := by decide +kernel

def word24_1486 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 208, 166, 197]
def tree24_1486 : Cert := .node [(16122,.node []),(16369,.node []),(16376,.node []),(7930,.node []),(8122,.node []),(8177,.node [(15567,.node [])]),(8178,.node [(15567,.node [])]),(8184,.node []),(12026,.node [(15857,.node []),(15860,.node []),(16213,.node [])]),(12273,.node [(15610,.node []),(15934,.node [])]),(12280,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node [(16213,.node []),(16337,.node [])]),(15345,.node [(15567,.node []),(15934,.node []),(16090,.node [])]),(15352,.node []),(15567,.node [(16241,.node []),(16368,.node [])]),(15610,.node [(16213,.node []),(16305,.node []),(16337,.node [])]),(15857,.node [(15934,.node []),(16058,.node []),(16090,.node [])]),(15860,.node [(16058,.node []),(16090,.node [])]),(15864,.node []),(15934,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16058,.node []),(16090,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1486 : Common74.tested7 word24_1486 [7916, 11614, 3005, 14699, 13979, 12167, 5751, 511] 66 tree24_1486 = true := by decide +kernel

def word24_1487 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 224, 149, 198]
def tree24_1487 : Cert := .node [(8177,.node [(16186,.node [])]),(8178,.node []),(8180,.node [(16186,.node [])]),(15283,.node [(15610,.node []),(15981,.node []),(15994,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15286,.node [(15610,.node []),(15965,.node []),(15993,.node []),(15994,.node []),(16205,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15315,.node [(15981,.node []),(15996,.node [])]),(15334,.node [(15965,.node [])]),(15345,.node [(16186,.node [])]),(15346,.node [(15965,.node [])]),(15348,.node [(16186,.node [])]),(15610,.node []),(15795,.node [(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15802,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15827,.node [(15981,.node [])]),(15857,.node [(16186,.node [])]),(15858,.node []),(15860,.node [(16186,.node [])]),(15864,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16186,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1487 : Common74.tested7 word24_1487 [12012, 7518, 3005, 14699, 11931, 14215, 5751, 511] 66 tree24_1487 = true := by decide +kernel

def word24_1488 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 140, 224, 150, 197]
def tree24_1488 : Cert := .node [(16369,.node []),(16370,.node []),(8177,.node []),(8178,.node []),(12214,.node []),(12262,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(14074,.node []),(14266,.node []),(14321,.node []),(14322,.node []),(14328,.node [(15315,.node []),(15827,.node [])]),(15283,.node [(16248,.node [])]),(15286,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15315,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15795,.node []),(15798,.node [(16353,.node [])]),(15827,.node []),(15846,.node [(16305,.node [])]),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16113,.node []),(16114,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16248,.node []),(16305,.node []),(16306,.node []),(16337,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1488 : Common74.tested7 word24_1488 [7916, 11614, 3005, 14699, 11931, 14215, 5751, 511] 66 tree24_1488 = true := by decide +kernel

def word24_1489 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 145, 162, 196, 204]
def tree24_1489 : Cert := .node [(12274,.node []),(15567,.node []),(15610,.node []),(15860,.node []),(15864,.node []),(15994,.node []),(16248,.node [])]
theorem cert24_1489 : Common74.tested7 word24_1489 [15084, 13662, 4029, 7531, 15003, 14215, 3703, 511] 65 tree24_1489 = true := by decide +kernel

def word24_1490 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 145, 164, 198, 204]
def tree24_1490 : Cert := .node [(8115,.node [(16236,.node [])]),(8118,.node [(16217,.node [])]),(8122,.node []),(8177,.node [(16174,.node [])]),(8180,.node [(16155,.node [])]),(8184,.node []),(12211,.node [(16236,.node [])]),(12214,.node [(16217,.node [])]),(12218,.node []),(12273,.node [(16174,.node [])]),(12276,.node [(16155,.node [])]),(12280,.node []),(15795,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15798,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15802,.node [(16241,.node []),(16244,.node [])]),(15857,.node [(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node [])]),(15860,.node [(15931,.node []),(16155,.node []),(16179,.node []),(16186,.node [])]),(15864,.node [(16179,.node []),(16182,.node [])]),(15931,.node []),(15934,.node []),(15993,.node []),(15996,.node []),(16155,.node []),(16174,.node []),(16179,.node []),(16182,.node []),(16186,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1490 : Common74.tested7 word24_1490 [15084, 11614, 1981, 7531, 15003, 14215, 3703, 511] 66 tree24_1490 = true := by decide +kernel

def word24_1491 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 145, 168, 196, 198]
def tree24_1491 : Cert := .node [(12274,.node []),(15610,.node []),(15857,.node []),(15864,.node []),(15994,.node []),(16248,.node [])]
theorem cert24_1491 : Common74.tested7 word24_1491 [15084, 7518, 4029, 13675, 15003, 14215, 3703, 511] 65 tree24_1491 = true := by decide +kernel

def part24_067 : List (List Nat) := [word24_1462,word24_1463,word24_1464,word24_1465,word24_1466,word24_1467,word24_1468,word24_1469,word24_1470,word24_1471,word24_1472,word24_1473,word24_1474,word24_1475,word24_1476,word24_1477,word24_1478,word24_1479,word24_1480,word24_1481,word24_1482,word24_1483,word24_1484,word24_1485,word24_1486,word24_1487,word24_1488,word24_1489,word24_1490,word24_1491]
theorem done24_067 (U : List Nat) (h : U ∈ part24_067) : fastFinish U = false := by
  simp only [part24_067,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1462
  · exact Common74.sound _ _ _ _ cert24_1463
  · exact Common74.sound _ _ _ _ cert24_1464
  · exact Common74.sound _ _ _ _ cert24_1465
  · exact Common74.sound _ _ _ _ cert24_1466
  · exact Common74.sound _ _ _ _ cert24_1467
  · exact Common74.sound _ _ _ _ cert24_1468
  · exact Common74.sound _ _ _ _ cert24_1469
  · exact Common74.sound _ _ _ _ cert24_1470
  · exact Common74.sound _ _ _ _ cert24_1471
  · exact Common74.sound _ _ _ _ cert24_1472
  · exact Common74.sound _ _ _ _ cert24_1473
  · exact Common74.sound _ _ _ _ cert24_1474
  · exact Common74.sound _ _ _ _ cert24_1475
  · exact Common74.sound _ _ _ _ cert24_1476
  · exact Common74.sound _ _ _ _ cert24_1477
  · exact Common74.sound _ _ _ _ cert24_1478
  · exact Common74.sound _ _ _ _ cert24_1479
  · exact Common74.sound _ _ _ _ cert24_1480
  · exact Common74.sound _ _ _ _ cert24_1481
  · exact Common74.sound _ _ _ _ cert24_1482
  · exact Common74.sound _ _ _ _ cert24_1483
  · exact Common74.sound _ _ _ _ cert24_1484
  · exact Common74.sound _ _ _ _ cert24_1485
  · exact Common74.sound _ _ _ _ cert24_1486
  · exact Common74.sound _ _ _ _ cert24_1487
  · exact Common74.sound _ _ _ _ cert24_1488
  · exact Common74.sound _ _ _ _ cert24_1489
  · exact Common74.sound _ _ _ _ cert24_1490
  · exact Common74.sound _ _ _ _ cert24_1491
end Phase75
#print axioms Phase75.done24_067
