module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1492 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 145, 196, 166, 204]
def tree24_1492 : Cert := .node [(7930,.node []),(8177,.node []),(8180,.node [(15567,.node []),(15963,.node [])]),(8184,.node []),(14074,.node []),(14259,.node [(16236,.node [])]),(14262,.node [(16217,.node [])]),(14266,.node []),(14291,.node [(15860,.node []),(15864,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(14310,.node [(16217,.node [])]),(14321,.node []),(14322,.node [(16217,.node [])]),(14324,.node [(15567,.node []),(15963,.node []),(16217,.node [])]),(14328,.node []),(15567,.node []),(15610,.node []),(15857,.node [(15934,.node [])]),(15860,.node [(15931,.node []),(15963,.node [])]),(15864,.node []),(15931,.node []),(15934,.node []),(15963,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1492 : Common74.tested7 word24_1492 [15084, 11614, 1981, 7531, 15003, 12167, 5751, 511] 66 tree24_1492 = true := by decide +kernel

def word24_1493 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 145, 196, 172, 198]
def tree24_1493 : Cert := .node [(7930,.node []),(8177,.node []),(8180,.node []),(8184,.node []),(14074,.node []),(14259,.node [(15982,.node []),(16236,.node [])]),(14262,.node [(16217,.node [])]),(14266,.node []),(14291,.node [(16236,.node [])]),(14310,.node [(15857,.node []),(15864,.node []),(16217,.node [])]),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15610,.node []),(15857,.node [(15934,.node [])]),(15860,.node []),(15864,.node []),(15934,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16217,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1493 : Common74.tested7 word24_1493 [15084, 7518, 1981, 11627, 15003, 12167, 5751, 511] 66 tree24_1493 = true := by decide +kernel

def word24_1494 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 161, 196, 78]
def tree24_1494 : Cert := .node [(8180,.node []),(12214,.node []),(12218,.node [(16229,.node [])]),(12276,.node []),(12280,.node []),(15857,.node []),(15860,.node []),(16229,.node []),(16244,.node [])]
theorem cert24_1494 : Common74.tested7 word24_1494 [14060, 7518, 3005, 7531, 15003, 14215, 3703, 8703] 65 tree24_1494 = true := by decide +kernel

def word24_1495 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 161, 196, 142]
def tree24_1495 : Cert := .node [(8180,.node []),(12218,.node []),(12280,.node []),(15857,.node []),(15860,.node [])]
theorem cert24_1495 : Common74.tested7 word24_1495 [14060, 7518, 3005, 7531, 15003, 14215, 11895, 511] 65 tree24_1495 = true := by decide +kernel

def word24_1496 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 161, 196, 198]
def tree24_1496 : Cert := .node [(8180,.node []),(12214,.node []),(12218,.node [(16229,.node [])]),(12276,.node []),(12280,.node []),(15857,.node []),(15860,.node []),(16229,.node []),(16244,.node [])]
theorem cert24_1496 : Common74.tested7 word24_1496 [14060, 7518, 3005, 15723, 15003, 14215, 3703, 511] 65 tree24_1496 = true := by decide +kernel

def word24_1497 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 161, 196, 204]
def tree24_1497 : Cert := .node [(8180,.node []),(12214,.node []),(12218,.node []),(12276,.node []),(12280,.node []),(15857,.node [])]
theorem cert24_1497 : Common74.tested7 word24_1497 [14060, 15710, 3005, 7531, 15003, 14215, 3703, 511] 65 tree24_1497 = true := by decide +kernel

def word24_1498 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 161, 196, 206]
def tree24_1498 : Cert := .node [(8180,.node []),(12214,.node []),(12218,.node [(16229,.node [])]),(12276,.node []),(12280,.node []),(15857,.node []),(15860,.node []),(16229,.node []),(16244,.node [])]
theorem cert24_1498 : Common74.tested7 word24_1498 [14060, 7518, 3005, 7531, 15003, 14215, 3703, 511] 66 tree24_1498 = true := by decide +kernel

def word24_1499 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 161, 198, 204]
def tree24_1499 : Cert := .node [(8118,.node []),(8122,.node [(16229,.node [])]),(8180,.node []),(8184,.node [(16167,.node [])]),(12214,.node []),(12218,.node [(15981,.node []),(16229,.node [])]),(12276,.node []),(12280,.node [(15919,.node []),(16167,.node [])]),(15795,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15798,.node [(16248,.node [])]),(15802,.node [(16229,.node []),(16244,.node [])]),(15857,.node [(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node [])]),(15860,.node [(16186,.node [])]),(15864,.node [(16167,.node []),(16182,.node [])]),(15919,.node []),(15934,.node []),(15981,.node []),(15996,.node []),(16143,.node []),(16167,.node []),(16174,.node []),(16182,.node []),(16186,.node []),(16205,.node []),(16229,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1499 : Common74.tested7 word24_1499 [14060, 11614, 3005, 7531, 15003, 14215, 3703, 511] 66 tree24_1499 = true := by decide +kernel

def word24_1500 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 162, 196, 77]
def tree24_1500 : Cert := .node [(14321,.node []),(14324,.node []),(15346,.node []),(16340,.node [])]
theorem cert24_1500 : Common74.tested7 word24_1500 [7916, 13662, 3005, 7531, 15003, 14215, 3703, 8703] 65 tree24_1500 = true := by decide +kernel

def word24_1501 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 162, 196, 141]
def tree24_1501 : Cert := .node [(14321,.node []),(14324,.node []),(15346,.node []),(16340,.node [])]
theorem cert24_1501 : Common74.tested7 word24_1501 [7916, 13662, 3005, 7531, 15003, 14215, 11895, 511] 65 tree24_1501 = true := by decide +kernel

def word24_1502 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 162, 196, 201]
def tree24_1502 : Cert := .node [(14324,.node []),(15346,.node []),(16340,.node [])]
theorem cert24_1502 : Common74.tested7 word24_1502 [7916, 13662, 11197, 7531, 15003, 14215, 3703, 511] 65 tree24_1502 = true := by decide +kernel

def word24_1503 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 162, 196, 204]
def tree24_1503 : Cert := .node []
theorem cert24_1503 : Common74.tested7 word24_1503 [16108, 13662, 3005, 7531, 15003, 14215, 3703, 511] 65 tree24_1503 = true := by decide +kernel

def word24_1504 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 162, 196, 205]
def tree24_1504 : Cert := .node [(14321,.node []),(14324,.node []),(15346,.node []),(16071,.node []),(16340,.node [])]
theorem cert24_1504 : Common74.tested7 word24_1504 [7916, 13662, 3005, 7531, 15003, 14215, 3703, 511] 66 tree24_1504 = true := by decide +kernel

def word24_1505 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 162, 197, 204]
def tree24_1505 : Cert := .node [(14031,.node []),(14074,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15346,.node [(16205,.node [])]),(15567,.node []),(15951,.node []),(16071,.node []),(16205,.node []),(16340,.node [])]
theorem cert24_1505 : Common74.tested7 word24_1505 [12012, 13662, 3005, 7531, 15003, 14215, 3703, 511] 66 tree24_1505 = true := by decide +kernel

def word24_1506 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 168, 196, 195]
def tree24_1506 : Cert := .node [(12274,.node []),(14324,.node []),(15346,.node []),(15857,.node []),(16114,.node []),(16368,.node [])]
theorem cert24_1506 : Common74.tested7 word24_1506 [7916, 7518, 11197, 13675, 15003, 14215, 3703, 511] 65 tree24_1506 = true := by decide +kernel

def word24_1507 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 168, 196, 198]
def tree24_1507 : Cert := .node [(12274,.node []),(15857,.node [])]
theorem cert24_1507 : Common74.tested7 word24_1507 [16108, 7518, 3005, 13675, 15003, 14215, 3703, 511] 65 tree24_1507 = true := by decide +kernel

def word24_1508 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 168, 196, 199]
def tree24_1508 : Cert := .node [(12274,.node []),(14321,.node []),(14324,.node []),(15346,.node []),(15857,.node []),(16114,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1508 : Common74.tested7 word24_1508 [7916, 7518, 3005, 13675, 15003, 14215, 3703, 511] 66 tree24_1508 = true := by decide +kernel

def word24_1509 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 168, 197, 198]
def tree24_1509 : Cert := .node [(12274,.node []),(14074,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15346,.node []),(15610,.node []),(15857,.node []),(15864,.node []),(15994,.node []),(16114,.node []),(16248,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1509 : Common74.tested7 word24_1509 [12012, 7518, 3005, 13675, 15003, 14215, 3703, 511] 66 tree24_1509 = true := by decide +kernel

def word24_1510 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 196, 141, 226]
def tree24_1510 : Cert := .node [(16369,.node []),(16372,.node []),(8177,.node []),(8180,.node []),(12273,.node []),(12276,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(15286,.node [(16241,.node [])]),(15334,.node []),(15345,.node []),(15346,.node [(16213,.node [])]),(15348,.node []),(15857,.node []),(15860,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16340,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1510 : Common74.tested7 word24_1510 [12012, 7518, 9149, 11627, 15003, 8071, 5751, 511] 66 tree24_1510 = true := by decide +kernel

def word24_1511 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 196, 142, 225]
def tree24_1511 : Cert := .node [(12273,.node []),(12276,.node []),(14074,.node []),(14266,.node []),(14321,.node []),(14322,.node []),(14328,.node []),(15857,.node []),(15860,.node []),(16241,.node [])]
theorem cert24_1511 : Common74.tested7 word24_1511 [7916, 11614, 9149, 11627, 15003, 8071, 5751, 511] 66 tree24_1511 = true := by decide +kernel

def word24_1512 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 196, 163, 204]
def tree24_1512 : Cert := .node [(8180,.node []),(14031,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15857,.node [])]
theorem cert24_1512 : Common74.tested7 word24_1512 [12012, 11614, 5053, 7531, 15003, 12167, 5751, 511] 66 tree24_1512 = true := by decide +kernel

def word24_1513 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 196, 166, 201]
def tree24_1513 : Cert := .node [(12276,.node [(15931,.node [])]),(14262,.node []),(14266,.node [(16213,.node [])]),(15098,.node [(16213,.node [])]),(15286,.node []),(15290,.node [(16213,.node [])]),(15334,.node []),(15346,.node [(16213,.node [])]),(15348,.node [(15903,.node []),(15931,.node [])]),(15352,.node [(16213,.node [])]),(15903,.node []),(15919,.node []),(15931,.node [(16340,.node [])]),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node [(16213,.node [])]),(16213,.node []),(16308,.node []),(16312,.node []),(16340,.node [])]
theorem cert24_1513 : Common74.tested7 word24_1513 [7916, 11614, 9149, 7531, 15003, 12167, 5751, 511] 66 tree24_1513 = true := by decide +kernel

def word24_1514 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 196, 169, 198]
def tree24_1514 : Cert := .node [(8180,.node []),(14031,.node [(15857,.node [])]),(14074,.node []),(14262,.node []),(14266,.node [(16229,.node [])]),(14310,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15857,.node []),(15860,.node []),(15934,.node []),(16229,.node []),(16244,.node [])]
theorem cert24_1514 : Common74.tested7 word24_1514 [12012, 7518, 5053, 11627, 15003, 12167, 5751, 511] 66 tree24_1514 = true := by decide +kernel

def word24_1515 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 196, 172, 195]
def tree24_1515 : Cert := .node [(8177,.node []),(12276,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14322,.node []),(14328,.node []),(15098,.node [(15857,.node [])]),(15286,.node [(16241,.node [])]),(15290,.node [(16241,.node [])]),(15334,.node [(15857,.node [])]),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node [(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node [])]),(15934,.node []),(16030,.node [(16241,.node [])]),(16054,.node []),(16058,.node []),(16114,.node []),(16241,.node []),(16308,.node []),(16312,.node []),(16368,.node [])]
theorem cert24_1515 : Common74.tested7 word24_1515 [7916, 7518, 9149, 11627, 15003, 12167, 5751, 511] 66 tree24_1515 = true := by decide +kernel

def word24_1516 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 224, 141, 198]
def tree24_1516 : Cert := .node [(16369,.node []),(16370,.node []),(16372,.node []),(8177,.node [(16186,.node [])]),(8178,.node []),(8180,.node [(16186,.node [])]),(12211,.node []),(12214,.node []),(12243,.node []),(12262,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(14074,.node []),(14266,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(14321,.node [(16186,.node [])]),(14322,.node []),(14324,.node [(16186,.node [])]),(14328,.node []),(15286,.node [(16241,.node [])]),(15334,.node [(16213,.node [])]),(15345,.node [(16186,.node [])]),(15346,.node [(16213,.node [])]),(15348,.node [(15827,.node []),(16186,.node [])]),(15795,.node [(16340,.node [])]),(15802,.node [(16085,.node []),(16213,.node []),(16337,.node []),(16340,.node [])]),(15827,.node [(16308,.node [])]),(15857,.node []),(15858,.node []),(15860,.node []),(16085,.node [(16186,.node [])]),(16101,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16186,.node [(16213,.node []),(16337,.node []),(16340,.node [])]),(16213,.node [(16306,.node [])]),(16229,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1516 : Common74.tested7 word24_1516 [12012, 7518, 3005, 11627, 15003, 14215, 5751, 511] 66 tree24_1516 = true := by decide +kernel

def word24_1517 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 148, 224, 142, 197]
def tree24_1517 : Cert := .node [(16369,.node []),(8177,.node []),(8178,.node []),(12273,.node []),(12276,.node []),(14074,.node []),(14321,.node []),(14328,.node []),(15286,.node [(16241,.node [])]),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15857,.node []),(15860,.node []),(16113,.node []),(16114,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1517 : Common74.tested7 word24_1517 [7916, 11614, 3005, 11627, 15003, 14215, 5751, 511] 66 tree24_1517 = true := by decide +kernel

def word24_1518 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 161, 196, 142, 212]
def tree24_1518 : Cert := .node [(12276,.node []),(14074,.node [(15857,.node []),(15860,.node [])]),(14262,.node []),(14266,.node [(16229,.node [])]),(14310,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15857,.node []),(15860,.node []),(16229,.node []),(16244,.node [])]
theorem cert24_1518 : Common74.tested7 word24_1518 [15084, 11614, 1981, 11627, 7835, 15239, 5751, 511] 66 tree24_1518 = true := by decide +kernel

def word24_1519 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 161, 196, 150, 204]
def tree24_1519 : Cert := .node [(8118,.node []),(8166,.node []),(8178,.node []),(8180,.node []),(8184,.node [(16167,.node [])]),(14031,.node [(15864,.node []),(16248,.node [])]),(14074,.node [(16205,.node [])]),(14262,.node []),(14266,.node [(15981,.node []),(16199,.node []),(16205,.node []),(16229,.node [])]),(14310,.node []),(14322,.node [(16205,.node [])]),(14324,.node [(15827,.node [])]),(14328,.node [(15827,.node []),(16167,.node []),(16199,.node [])]),(15795,.node [(16236,.node [])]),(15798,.node []),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node [(16167,.node [])]),(15981,.node []),(15996,.node []),(16167,.node []),(16182,.node []),(16199,.node []),(16205,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1519 : Common74.tested7 word24_1519 [15084, 11614, 1981, 7531, 11931, 15239, 5751, 511] 66 tree24_1519 = true := by decide +kernel

def word24_1520 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 161, 196, 156, 198]
def tree24_1520 : Cert := .node [(8118,.node []),(8166,.node [(14266,.node [])]),(8178,.node []),(8180,.node []),(8184,.node []),(14031,.node [(15857,.node []),(15864,.node []),(16248,.node [])]),(14074,.node [(16205,.node [])]),(14262,.node []),(14266,.node [(15846,.node []),(15981,.node []),(16205,.node []),(16229,.node []),(16230,.node [])]),(14310,.node [(15857,.node []),(15864,.node [])]),(14322,.node [(16205,.node [])]),(14324,.node []),(14328,.node [(15846,.node [])]),(15798,.node [(16248,.node [])]),(15846,.node []),(15857,.node [(16182,.node [])]),(15858,.node []),(15860,.node []),(15864,.node [(16182,.node [])]),(15981,.node []),(15996,.node []),(16182,.node []),(16205,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1520 : Common74.tested7 word24_1520 [15084, 7518, 1981, 11627, 11931, 15239, 5751, 511] 66 tree24_1520 = true := by decide +kernel

def word24_1521 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 161, 196, 208, 142]
def tree24_1521 : Cert := .node [(14074,.node [(15857,.node []),(15860,.node [])]),(14322,.node []),(15857,.node []),(15860,.node []),(16229,.node []),(16244,.node [])]
theorem cert24_1521 : Common74.tested7 word24_1521 [15084, 7518, 6077, 7531, 11931, 15239, 9847, 511] 65 tree24_1521 = true := by decide +kernel

def part24_068 : List (List Nat) := [word24_1492,word24_1493,word24_1494,word24_1495,word24_1496,word24_1497,word24_1498,word24_1499,word24_1500,word24_1501,word24_1502,word24_1503,word24_1504,word24_1505,word24_1506,word24_1507,word24_1508,word24_1509,word24_1510,word24_1511,word24_1512,word24_1513,word24_1514,word24_1515,word24_1516,word24_1517,word24_1518,word24_1519,word24_1520,word24_1521]
theorem done24_068 (U : List Nat) (h : U ∈ part24_068) : fastFinish U = false := by
  simp only [part24_068,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1492
  · exact Common74.sound _ _ _ _ cert24_1493
  · exact Common74.sound _ _ _ _ cert24_1494
  · exact Common74.sound _ _ _ _ cert24_1495
  · exact Common74.sound _ _ _ _ cert24_1496
  · exact Common74.sound _ _ _ _ cert24_1497
  · exact Common74.sound _ _ _ _ cert24_1498
  · exact Common74.sound _ _ _ _ cert24_1499
  · exact Common74.sound _ _ _ _ cert24_1500
  · exact Common74.sound _ _ _ _ cert24_1501
  · exact Common74.sound _ _ _ _ cert24_1502
  · exact Common74.sound _ _ _ _ cert24_1503
  · exact Common74.sound _ _ _ _ cert24_1504
  · exact Common74.sound _ _ _ _ cert24_1505
  · exact Common74.sound _ _ _ _ cert24_1506
  · exact Common74.sound _ _ _ _ cert24_1507
  · exact Common74.sound _ _ _ _ cert24_1508
  · exact Common74.sound _ _ _ _ cert24_1509
  · exact Common74.sound _ _ _ _ cert24_1510
  · exact Common74.sound _ _ _ _ cert24_1511
  · exact Common74.sound _ _ _ _ cert24_1512
  · exact Common74.sound _ _ _ _ cert24_1513
  · exact Common74.sound _ _ _ _ cert24_1514
  · exact Common74.sound _ _ _ _ cert24_1515
  · exact Common74.sound _ _ _ _ cert24_1516
  · exact Common74.sound _ _ _ _ cert24_1517
  · exact Common74.sound _ _ _ _ cert24_1518
  · exact Common74.sound _ _ _ _ cert24_1519
  · exact Common74.sound _ _ _ _ cert24_1520
  · exact Common74.sound _ _ _ _ cert24_1521
end Phase75
#print axioms Phase75.done24_068
