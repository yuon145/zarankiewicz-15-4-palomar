module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1522 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 162, 196, 141, 212]
def tree24_1522 : Cert := .node [(8178,.node []),(14322,.node []),(15345,.node []),(15348,.node []),(15857,.node []),(15860,.node []),(16114,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1522 : Common74.tested7 word24_1522 [12012, 14686, 1981, 11627, 7835, 15239, 5751, 511] 66 tree24_1522 = true := by decide +kernel

def word24_1523 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 162, 196, 149, 204]
def tree24_1523 : Cert := .node [(14322,.node [(16205,.node [])]),(15567,.node []),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15951,.node []),(15994,.node []),(16205,.node []),(16248,.node [])]
theorem cert24_1523 : Common74.tested7 word24_1523 [12012, 14686, 1981, 7531, 11931, 15239, 5751, 511] 66 tree24_1523 = true := by decide +kernel

def word24_1524 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 162, 196, 208, 141]
def tree24_1524 : Cert := .node [(12274,.node []),(14322,.node []),(15345,.node []),(15857,.node []),(15860,.node []),(16114,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1524 : Common74.tested7 word24_1524 [7916, 14686, 6077, 7531, 11931, 15239, 9847, 511] 65 tree24_1524 = true := by decide +kernel

def word24_1525 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 164, 208, 141, 198]
def tree24_1525 : Cert := .node [(16369,.node []),(8177,.node [(16174,.node [])]),(12211,.node []),(12218,.node [(16213,.node [])]),(12243,.node []),(12273,.node []),(12274,.node []),(14310,.node []),(14321,.node [(16174,.node [])]),(14324,.node []),(14328,.node []),(15098,.node [(16213,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15345,.node [(16174,.node [])]),(15346,.node [(16213,.node [])]),(15352,.node [(16213,.node [])]),(15846,.node []),(15857,.node []),(15860,.node []),(16113,.node []),(16174,.node [(16337,.node [])]),(16213,.node [(16298,.node [])]),(16229,.node []),(16230,.node []),(16241,.node []),(16244,.node []),(16298,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1525 : Common74.tested7 word24_1525 [12012, 7518, 3005, 11627, 13979, 15239, 5751, 511] 66 tree24_1525 = true := by decide +kernel

def word24_1526 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 164, 208, 142, 197]
def tree24_1526 : Cert := .node [(16369,.node []),(8122,.node []),(8177,.node []),(8178,.node []),(12273,.node []),(14262,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node [(15857,.node []),(15860,.node []),(16213,.node [])]),(15345,.node []),(15352,.node []),(15857,.node []),(15860,.node []),(16113,.node []),(16114,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1526 : Common74.tested7 word24_1526 [7916, 11614, 3005, 11627, 13979, 15239, 5751, 511] 66 tree24_1526 = true := by decide +kernel

def word24_1527 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 168, 196, 149, 198]
def tree24_1527 : Cert := .node [(14322,.node [(16205,.node [])]),(15610,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(15994,.node []),(16205,.node []),(16248,.node [])]
theorem cert24_1527 : Common74.tested7 word24_1527 [12012, 7518, 1981, 14699, 11931, 15239, 5751, 511] 66 tree24_1527 = true := by decide +kernel

def word24_1528 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 176, 196, 141, 198]
def tree24_1528 : Cert := .node [(8122,.node [(16213,.node [])]),(8177,.node []),(8178,.node []),(14074,.node []),(14266,.node [(16213,.node [])]),(14321,.node []),(14322,.node []),(14328,.node []),(15798,.node []),(15802,.node [(16213,.node [])]),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16186,.node []),(16213,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1528 : Common74.tested7 word24_1528 [12012, 7518, 1981, 11627, 15003, 15239, 5751, 511] 66 tree24_1528 = true := by decide +kernel

def word24_1529 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 196, 208, 141, 166]
def tree24_1529 : Cert := .node [(16369,.node []),(8177,.node [(15934,.node [])]),(12273,.node []),(14074,.node []),(14262,.node []),(14266,.node [(16229,.node [])]),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node []),(15290,.node [(16229,.node [])]),(15345,.node []),(15346,.node []),(15352,.node []),(15857,.node []),(15860,.node []),(15934,.node []),(16058,.node []),(16113,.node []),(16114,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_1529 : Common74.tested7 word24_1529 [12012, 7518, 3005, 11627, 13979, 8071, 12919, 511] 66 tree24_1529 = true := by decide +kernel

def word24_1530 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 138, 196, 208, 142, 165]
def tree24_1530 : Cert := .node [(12273,.node []),(15098,.node [(15857,.node []),(15860,.node [])]),(15290,.node [(16229,.node [])]),(15345,.node []),(15346,.node []),(15352,.node []),(15857,.node []),(15860,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1530 : Common74.tested7 word24_1530 [7916, 11614, 3005, 11627, 13979, 8071, 12919, 511] 66 tree24_1530 = true := by decide +kernel

def word24_1531 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 196, 78]
def tree24_1531 : Cert := .node [(7930,.node []),(8180,.node []),(8184,.node []),(12026,.node []),(12218,.node [(16213,.node [])]),(12274,.node [(16205,.node [])]),(12276,.node []),(12280,.node []),(15610,.node [(16213,.node [])]),(15860,.node [(15963,.node [])]),(15864,.node []),(15963,.node []),(15965,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1531 : Common74.tested7 word24_1531 [15084, 5982, 3517, 7531, 15003, 14215, 3703, 8703] 65 tree24_1531 = true := by decide +kernel

def word24_1532 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 196, 142]
def tree24_1532 : Cert := .node [(7930,.node []),(8180,.node [(15567,.node [])]),(8184,.node []),(12026,.node []),(12218,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(15567,.node []),(15610,.node [(16213,.node [])]),(15860,.node []),(15864,.node []),(15965,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1532 : Common74.tested7 word24_1532 [15084, 5982, 3517, 7531, 15003, 14215, 11895, 511] 65 tree24_1532 = true := by decide +kernel

def word24_1533 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 196, 198]
def tree24_1533 : Cert := .node [(7930,.node []),(8180,.node []),(8184,.node []),(12026,.node []),(12218,.node [(16213,.node [])]),(12243,.node [(15860,.node [])]),(12274,.node []),(12276,.node []),(12280,.node []),(15860,.node []),(16213,.node []),(16244,.node [])]
theorem cert24_1533 : Common74.tested7 word24_1533 [15084, 5982, 3517, 15723, 15003, 14215, 3703, 511] 65 tree24_1533 = true := by decide +kernel

def word24_1534 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 196, 202]
def tree24_1534 : Cert := .node [(7930,.node []),(8180,.node []),(8184,.node []),(12243,.node [(16236,.node [])]),(12274,.node [(16205,.node [])]),(12276,.node []),(15860,.node [(15963,.node [])]),(15963,.node []),(15965,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1534 : Common74.tested7 word24_1534 [15084, 5982, 11709, 7531, 15003, 14215, 3703, 511] 65 tree24_1534 = true := by decide +kernel

def word24_1535 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 196, 206]
def tree24_1535 : Cert := .node [(7930,.node []),(8180,.node [(15567,.node [])]),(8184,.node []),(12026,.node []),(12218,.node [(16213,.node [])]),(12243,.node [(15860,.node []),(15864,.node []),(16236,.node [])]),(12274,.node [(16205,.node [])]),(12276,.node [(15567,.node [])]),(12280,.node []),(15567,.node [(16244,.node [])]),(15610,.node [(16213,.node [])]),(15860,.node [(15963,.node [])]),(15864,.node []),(15963,.node []),(15965,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1535 : Common74.tested7 word24_1535 [15084, 5982, 3517, 7531, 15003, 14215, 3703, 511] 66 tree24_1535 = true := by decide +kernel

def word24_1536 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 198, 204]
def tree24_1536 : Cert := .node [(7930,.node []),(8122,.node [(16213,.node [])]),(8147,.node [(15860,.node []),(15864,.node []),(16236,.node [])]),(8178,.node [(16205,.node [])]),(8180,.node [(15567,.node []),(15827,.node []),(16155,.node [])]),(8184,.node [(15827,.node [])]),(12026,.node []),(12218,.node []),(12243,.node [(15860,.node []),(15864,.node [])]),(12274,.node []),(12276,.node [(15567,.node []),(15827,.node [])]),(12280,.node [(15827,.node [])]),(15567,.node [(16244,.node [])]),(15610,.node [(16213,.node [])]),(15798,.node [(15963,.node []),(16217,.node [])]),(15802,.node [(16213,.node [])]),(15827,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15846,.node [(15965,.node []),(16217,.node [])]),(15858,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15860,.node [(15963,.node []),(16155,.node []),(16211,.node []),(16217,.node [])]),(15864,.node [(16211,.node []),(16213,.node [])]),(15963,.node []),(15965,.node []),(15994,.node []),(15996,.node []),(16155,.node []),(16186,.node []),(16205,.node []),(16211,.node []),(16213,.node []),(16217,.node []),(16236,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1536 : Common74.tested7 word24_1536 [15084, 10078, 3517, 7531, 15003, 14215, 3703, 511] 66 tree24_1536 = true := by decide +kernel

def word24_1537 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 162, 200, 198]
def tree24_1537 : Cert := .node [(8147,.node []),(8178,.node []),(12026,.node []),(12218,.node []),(12243,.node []),(12274,.node []),(12276,.node [(15827,.node [(15162,.node [])]),(16155,.node [])]),(12280,.node [(15827,.node [(15158,.node [])])]),(15827,.node [(15996,.node [])]),(15858,.node [(15965,.node [])]),(15963,.node []),(15965,.node []),(15994,.node []),(15996,.node []),(16155,.node []),(16186,.node []),(16211,.node []),(16217,.node []),(16242,.node []),(16248,.node [])]
theorem cert24_1537 : Common74.tested7 word24_1537 [15084, 5982, 7613, 11627, 15003, 14215, 3703, 511] 65 tree24_1537 = true := by decide +kernel

def word24_1538 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 164, 198, 202]
def tree24_1538 : Cert := .node [(8177,.node []),(8184,.node []),(12273,.node []),(12280,.node []),(15795,.node [(16248,.node [])]),(15798,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15802,.node [(16241,.node [])]),(15857,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1538 : Common74.tested7 word24_1538 [15084, 3934, 9661, 7531, 15003, 14215, 3703, 511] 66 tree24_1538 = true := by decide +kernel

def word24_1539 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 164, 200, 198]
def tree24_1539 : Cert := .node [(8177,.node []),(12273,.node []),(12280,.node []),(15795,.node []),(15802,.node []),(15857,.node []),(15864,.node []),(16241,.node [])]
theorem cert24_1539 : Common74.tested7 word24_1539 [15084, 8030, 5565, 11627, 15003, 14215, 3703, 511] 65 tree24_1539 = true := by decide +kernel

def word24_1540 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 168, 196, 198]
def tree24_1540 : Cert := .node [(8177,.node []),(12273,.node []),(12280,.node []),(15610,.node []),(15857,.node []),(15864,.node []),(16241,.node [])]
theorem cert24_1540 : Common74.tested7 word24_1540 [15084, 8030, 3517, 13675, 15003, 14215, 3703, 511] 65 tree24_1540 = true := by decide +kernel

def word24_1541 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 168, 198, 198]
def tree24_1541 : Cert := .node [(8177,.node [(15846,.node [])]),(8184,.node [(15846,.node [])]),(12273,.node [(15846,.node [])]),(12280,.node [(15846,.node [])]),(15610,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1541 : Common74.tested7 word24_1541 [15084, 3934, 3517, 13675, 15003, 14215, 3703, 511] 66 tree24_1541 = true := by decide +kernel

def word24_1542 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 196, 142, 226]
def tree24_1542 : Cert := .node [(12026,.node []),(12273,.node [(15567,.node [])]),(12276,.node [(15567,.node [])]),(12280,.node []),(14074,.node [(15857,.node []),(15860,.node [])]),(14266,.node [(16213,.node [])]),(14321,.node [(15567,.node []),(15610,.node [])]),(14322,.node [(15567,.node []),(16205,.node [])]),(14324,.node [(15567,.node []),(15610,.node [])]),(14328,.node []),(15567,.node [(16241,.node []),(16244,.node [])]),(15610,.node [(16213,.node [])]),(15857,.node [(15965,.node [])]),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1542 : Common74.tested7 word24_1542 [15084, 3934, 9661, 11627, 15003, 8071, 5751, 511] 66 tree24_1542 = true := by decide +kernel

def word24_1543 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 196, 166, 202]
def tree24_1543 : Cert := .node [(7930,.node []),(8177,.node []),(8180,.node [(15567,.node []),(15931,.node [])]),(8184,.node []),(14074,.node []),(14259,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(14266,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(14291,.node [(16236,.node [])]),(14321,.node []),(14322,.node [(16205,.node [])]),(14324,.node [(15931,.node [])]),(14328,.node []),(15567,.node [(16244,.node [])]),(15610,.node [(16213,.node [])]),(15857,.node []),(15860,.node [(15931,.node []),(15963,.node [])]),(15864,.node []),(15931,.node []),(15963,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1543 : Common74.tested7 word24_1543 [15084, 3934, 9661, 7531, 15003, 12167, 5751, 511] 66 tree24_1543 = true := by decide +kernel

def word24_1544 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 196, 170, 198]
def tree24_1544 : Cert := .node [(7930,.node []),(8177,.node []),(8180,.node []),(8184,.node []),(14074,.node []),(14259,.node [(16236,.node [])]),(14266,.node [(16213,.node []),(16229,.node [])]),(14291,.node [(15860,.node []),(15864,.node []),(15981,.node []),(16236,.node [])]),(14321,.node []),(14322,.node [(16205,.node [])]),(14324,.node []),(14328,.node []),(15610,.node [(16213,.node [])]),(15857,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1544 : Common74.tested7 word24_1544 [15084, 3934, 5565, 11627, 15003, 12167, 5751, 511] 66 tree24_1544 = true := by decide +kernel

def word24_1545 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 200, 166, 198]
def tree24_1545 : Cert := .node [(7930,.node []),(8115,.node [(15996,.node [])]),(8122,.node []),(8147,.node []),(8177,.node []),(8178,.node []),(8184,.node []),(14074,.node []),(14259,.node [(15996,.node []),(16248,.node [])]),(14266,.node [(16241,.node [])]),(14291,.node [(15864,.node [])]),(14321,.node [(16186,.node [])]),(14322,.node []),(14324,.node [(15567,.node []),(15827,.node []),(15931,.node []),(16155,.node []),(16179,.node []),(16186,.node [])]),(14328,.node [(15827,.node []),(16179,.node [])]),(15567,.node []),(15610,.node []),(15795,.node [(15965,.node []),(15996,.node [])]),(15802,.node []),(15827,.node [(15996,.node [])]),(15857,.node []),(15858,.node [(15965,.node [])]),(15864,.node []),(15931,.node []),(15963,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16155,.node []),(16179,.node []),(16186,.node []),(16211,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16248,.node [])]
theorem cert24_1545 : Common74.tested7 word24_1545 [15084, 3934, 3517, 13675, 15003, 12167, 5751, 511] 66 tree24_1545 = true := by decide +kernel

def word24_1546 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 145, 224, 142, 198]
def tree24_1546 : Cert := .node [(7930,.node [(15795,.node []),(15798,.node []),(15857,.node []),(15860,.node [])]),(8177,.node [(15567,.node []),(15610,.node [])]),(8178,.node []),(8180,.node [(15567,.node []),(15610,.node [])]),(12026,.node [(15795,.node []),(15798,.node [])]),(12211,.node [(15610,.node []),(15965,.node []),(15996,.node [])]),(12243,.node [(15981,.node [])]),(12273,.node [(15567,.node [])]),(12274,.node []),(12276,.node [(15567,.node [])]),(15567,.node [(16241,.node []),(16244,.node [])]),(15610,.node [(16213,.node [])]),(15795,.node [(15965,.node []),(15994,.node []),(15996,.node [])]),(15798,.node [(15981,.node []),(15993,.node []),(15994,.node [])]),(15827,.node [(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node [])]),(15846,.node [(15965,.node [])]),(15857,.node [(15965,.node [])]),(15858,.node [(15965,.node [])]),(15860,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16242,.node []),(16244,.node [])]
theorem cert24_1546 : Common74.tested7 word24_1546 [15084, 3934, 3517, 11627, 15003, 14215, 5751, 511] 66 tree24_1546 = true := by decide +kernel

def word24_1547 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 161, 198, 204]
def tree24_1547 : Cert := .node [(7887,.node [(12280,.node [])]),(8166,.node [(16217,.node [])]),(8180,.node [(15827,.node [])]),(8184,.node [(11983,.node []),(15827,.node []),(16199,.node [])]),(11983,.node [(15864,.node [])]),(12262,.node [(16217,.node [])]),(12276,.node [(15827,.node [])]),(12280,.node [(15567,.node []),(15827,.node []),(16199,.node [])]),(15567,.node []),(15610,.node [(16213,.node [])]),(15798,.node [(16217,.node [])]),(15802,.node [(16213,.node [])]),(15827,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15846,.node [(16217,.node [])]),(15858,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15860,.node [(16217,.node [])]),(15864,.node [(16199,.node []),(16213,.node [])]),(15951,.node []),(15965,.node []),(15982,.node []),(15996,.node []),(16143,.node []),(16174,.node []),(16199,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16230,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1547 : Common74.tested7 word24_1547 [14060, 11102, 3517, 7531, 15003, 14215, 3703, 511] 66 tree24_1547 = true := by decide +kernel

def word24_1548 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 161, 200, 198]
def tree24_1548 : Cert := .node [(11983,.node []),(12262,.node []),(12276,.node [(15827,.node [(15150,.node [])])]),(12280,.node [(15827,.node []),(16199,.node [])]),(15827,.node [(16236,.node [])]),(15858,.node [(16205,.node [])]),(15951,.node []),(15982,.node []),(16143,.node []),(16174,.node []),(16199,.node []),(16205,.node []),(16213,.node []),(16230,.node []),(16236,.node []),(16244,.node [])]
theorem cert24_1548 : Common74.tested7 word24_1548 [14060, 7006, 7613, 11627, 15003, 14215, 3703, 511] 65 tree24_1548 = true := by decide +kernel

def word24_1549 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 195, 204]
def tree24_1549 : Cert := .node [(14031,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14322,.node []),(14324,.node []),(14328,.node [(15567,.node [])]),(15345,.node []),(15567,.node []),(15798,.node []),(15802,.node []),(16039,.node []),(16294,.node []),(16308,.node [])]
theorem cert24_1549 : Common74.tested7 word24_1549 [12012, 11102, 5565, 7531, 15003, 14215, 3703, 511] 66 tree24_1549 = true := by decide +kernel

def word24_1550 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 197, 202]
def tree24_1550 : Cert := .node [(14074,.node []),(14259,.node []),(14266,.node []),(14291,.node []),(14321,.node []),(14322,.node [(16217,.node [])]),(14328,.node [(16167,.node [])]),(15345,.node []),(15352,.node [(16167,.node [])]),(15795,.node []),(15827,.node []),(16167,.node [(16344,.node [])]),(16217,.node []),(16291,.node []),(16305,.node []),(16312,.node []),(16323,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1550 : Common74.tested7 word24_1550 [12012, 7006, 9661, 7531, 15003, 14215, 3703, 511] 66 tree24_1550 = true := by decide +kernel

def word24_1551 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 198, 201]
def tree24_1551 : Cert := .node [(14031,.node []),(14074,.node []),(14259,.node []),(14262,.node [(16217,.node [])]),(14266,.node []),(14291,.node []),(14310,.node [(16217,.node [])]),(14321,.node [(16174,.node [])]),(14322,.node [(16217,.node [])]),(14324,.node [(16217,.node [])]),(14328,.node [(16143,.node []),(16167,.node [])]),(15345,.node [(16174,.node [])]),(15352,.node [(15827,.node []),(16167,.node [])]),(15567,.node []),(15795,.node []),(15798,.node [(16217,.node [])]),(15802,.node []),(15827,.node []),(15919,.node []),(16015,.node []),(16039,.node []),(16043,.node []),(16075,.node []),(16143,.node []),(16167,.node [(16344,.node [])]),(16174,.node [(16337,.node [])]),(16217,.node [(16294,.node [])]),(16267,.node []),(16270,.node []),(16291,.node []),(16294,.node []),(16298,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16323,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1551 : Common74.tested7 word24_1551 [7916, 11102, 9661, 7531, 15003, 14215, 3703, 511] 66 tree24_1551 = true := by decide +kernel

def part24_069 : List (List Nat) := [word24_1522,word24_1523,word24_1524,word24_1525,word24_1526,word24_1527,word24_1528,word24_1529,word24_1530,word24_1531,word24_1532,word24_1533,word24_1534,word24_1535,word24_1536,word24_1537,word24_1538,word24_1539,word24_1540,word24_1541,word24_1542,word24_1543,word24_1544,word24_1545,word24_1546,word24_1547,word24_1548,word24_1549,word24_1550,word24_1551]
theorem done24_069 (U : List Nat) (h : U ∈ part24_069) : fastFinish U = false := by
  simp only [part24_069,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1522
  · exact Common74.sound _ _ _ _ cert24_1523
  · exact Common74.sound _ _ _ _ cert24_1524
  · exact Common74.sound _ _ _ _ cert24_1525
  · exact Common74.sound _ _ _ _ cert24_1526
  · exact Common74.sound _ _ _ _ cert24_1527
  · exact Common74.sound _ _ _ _ cert24_1528
  · exact Common74.sound _ _ _ _ cert24_1529
  · exact Common74.sound _ _ _ _ cert24_1530
  · exact Common74.sound _ _ _ _ cert24_1531
  · exact Common74.sound _ _ _ _ cert24_1532
  · exact Common74.sound _ _ _ _ cert24_1533
  · exact Common74.sound _ _ _ _ cert24_1534
  · exact Common74.sound _ _ _ _ cert24_1535
  · exact Common74.sound _ _ _ _ cert24_1536
  · exact Common74.sound _ _ _ _ cert24_1537
  · exact Common74.sound _ _ _ _ cert24_1538
  · exact Common74.sound _ _ _ _ cert24_1539
  · exact Common74.sound _ _ _ _ cert24_1540
  · exact Common74.sound _ _ _ _ cert24_1541
  · exact Common74.sound _ _ _ _ cert24_1542
  · exact Common74.sound _ _ _ _ cert24_1543
  · exact Common74.sound _ _ _ _ cert24_1544
  · exact Common74.sound _ _ _ _ cert24_1545
  · exact Common74.sound _ _ _ _ cert24_1546
  · exact Common74.sound _ _ _ _ cert24_1547
  · exact Common74.sound _ _ _ _ cert24_1548
  · exact Common74.sound _ _ _ _ cert24_1549
  · exact Common74.sound _ _ _ _ cert24_1550
  · exact Common74.sound _ _ _ _ cert24_1551
end Phase75
#print axioms Phase75.done24_069
