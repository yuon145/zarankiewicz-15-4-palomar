module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1552 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 200, 195]
def tree24_1552 : Cert := .node [(14074,.node []),(14266,.node []),(14322,.node []),(14328,.node []),(15802,.node [])]
theorem cert24_1552 : Common74.tested7 word24_1552 [7916, 7006, 13757, 11627, 15003, 14215, 3703, 511] 65 tree24_1552 = true := by decide +kernel

def word24_1553 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 200, 197]
def tree24_1553 : Cert := .node [(14321,.node []),(14328,.node []),(15345,.node []),(15795,.node []),(15827,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1553 : Common74.tested7 word24_1553 [7916, 15198, 5565, 11627, 15003, 14215, 3703, 511] 65 tree24_1553 = true := by decide +kernel

def word24_1554 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 200, 198]
def tree24_1554 : Cert := .node [(15795,.node []),(15802,.node []),(15827,.node []),(16167,.node [])]
theorem cert24_1554 : Common74.tested7 word24_1554 [16108, 7006, 5565, 11627, 15003, 14215, 3703, 511] 65 tree24_1554 = true := by decide +kernel

def word24_1555 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 164, 200, 199]
def tree24_1555 : Cert := .node [(14074,.node []),(14259,.node []),(14266,.node []),(14291,.node []),(14321,.node []),(14322,.node []),(14328,.node [(16167,.node [])]),(15345,.node []),(15795,.node []),(15802,.node []),(15827,.node []),(16167,.node []),(16291,.node []),(16305,.node []),(16323,.node []),(16337,.node [])]
theorem cert24_1555 : Common74.tested7 word24_1555 [7916, 7006, 5565, 11627, 15003, 14215, 3703, 511] 66 tree24_1555 = true := by decide +kernel

def word24_1556 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 168, 196, 195]
def tree24_1556 : Cert := .node [(8177,.node []),(12280,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15345,.node []),(15610,.node []),(15802,.node []),(15858,.node []),(15864,.node []),(16113,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1556 : Common74.tested7 word24_1556 [7916, 7006, 11709, 13675, 15003, 14215, 3703, 511] 65 tree24_1556 = true := by decide +kernel

def word24_1557 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 168, 196, 198]
def tree24_1557 : Cert := .node [(8177,.node []),(12273,.node []),(12280,.node []),(15610,.node []),(15802,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(16241,.node [])]
theorem cert24_1557 : Common74.tested7 word24_1557 [16108, 7006, 3517, 13675, 15003, 14215, 3703, 511] 65 tree24_1557 = true := by decide +kernel

def word24_1558 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 168, 196, 199]
def tree24_1558 : Cert := .node [(16369,.node []),(8177,.node []),(12273,.node []),(12280,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15345,.node [(15610,.node [])]),(15610,.node [(16337,.node [])]),(15802,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(16113,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1558 : Common74.tested7 word24_1558 [7916, 7006, 3517, 13675, 15003, 14215, 3703, 511] 66 tree24_1558 = true := by decide +kernel

def word24_1559 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 168, 197, 198]
def tree24_1559 : Cert := .node [(16369,.node []),(16376,.node []),(8177,.node [(16270,.node [])]),(8184,.node []),(12273,.node []),(12280,.node []),(14074,.node []),(14262,.node [(15993,.node [])]),(14266,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15345,.node [(15610,.node [])]),(15352,.node []),(15610,.node [(16337,.node [])]),(15802,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(15993,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16120,.node []),(16217,.node []),(16241,.node []),(16248,.node []),(16270,.node []),(16298,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1559 : Common74.tested7 word24_1559 [12012, 7006, 3517, 13675, 15003, 14215, 3703, 511] 66 tree24_1559 = true := by decide +kernel

def word24_1560 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 196, 142, 225]
def tree24_1560 : Cert := .node [(12211,.node []),(12214,.node []),(12243,.node [(14328,.node [])]),(12262,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(14074,.node [(15795,.node []),(15798,.node []),(15827,.node [])]),(14266,.node [(15827,.node [])]),(14321,.node []),(14322,.node []),(14328,.node [(15827,.node [])]),(15795,.node []),(15798,.node [(15993,.node []),(16217,.node [])]),(15827,.node [(15993,.node [])]),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16248,.node [])]
theorem cert24_1560 : Common74.tested7 word24_1560 [7916, 11102, 9661, 11627, 15003, 8071, 5751, 511] 66 tree24_1560 = true := by decide +kernel

def word24_1561 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 196, 165, 202]
def tree24_1561 : Cert := .node [(8166,.node []),(8177,.node []),(8180,.node []),(8184,.node [(16167,.node [])]),(14321,.node []),(14328,.node [(16167,.node []),(16199,.node [])]),(15795,.node [(15965,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15827,.node [(15996,.node [])]),(15857,.node []),(15858,.node [(15965,.node [])]),(15864,.node [(16167,.node [])]),(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16167,.node []),(16199,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1561 : Common74.tested7 word24_1561 [12012, 7006, 9661, 7531, 15003, 12167, 5751, 511] 66 tree24_1561 = true := by decide +kernel

def word24_1562 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 196, 166, 201]
def tree24_1562 : Cert := .node [(7887,.node []),(8115,.node []),(8118,.node [(16217,.node [])]),(8122,.node [(16213,.node [])]),(8147,.node []),(12273,.node []),(12276,.node []),(12280,.node [(14031,.node [])]),(14031,.node [(15802,.node [])]),(14259,.node [(16092,.node [])]),(14262,.node [(16217,.node [])]),(14266,.node [(15567,.node []),(16085,.node []),(16205,.node []),(16213,.node [])]),(14291,.node [(15348,.node []),(15352,.node [])]),(15345,.node []),(15348,.node [(15567,.node []),(15827,.node [])]),(15352,.node [(15827,.node [])]),(15567,.node []),(15795,.node [(15965,.node []),(16092,.node [])]),(15798,.node [(15965,.node []),(16217,.node [])]),(15802,.node [(16085,.node []),(16213,.node [])]),(15827,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16092,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16332,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1562 : Common74.tested7 word24_1562 [7916, 11102, 9661, 7531, 15003, 12167, 5751, 511] 66 tree24_1562 = true := by decide +kernel

def word24_1563 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 196, 169, 198]
def tree24_1563 : Cert := .node [(7887,.node [(14321,.node []),(14328,.node []),(15857,.node []),(15858,.node []),(16241,.node [])]),(8166,.node [(16217,.node [])]),(8177,.node [(14031,.node []),(16174,.node [])]),(8180,.node []),(8184,.node [(14031,.node [])]),(14031,.node [(15802,.node []),(15857,.node []),(15858,.node []),(16241,.node [])]),(14310,.node [(16217,.node [])]),(14321,.node [(16174,.node [])]),(14324,.node []),(14328,.node []),(15610,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16174,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1563 : Common74.tested7 word24_1563 [12012, 7006, 5565, 11627, 15003, 12167, 5751, 511] 66 tree24_1563 = true := by decide +kernel

def word24_1564 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 196, 172, 195]
def tree24_1564 : Cert := .node [(8177,.node []),(12026,.node []),(12214,.node []),(12218,.node []),(12262,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(14328,.node []),(15345,.node [(15610,.node []),(15846,.node [])]),(15610,.node [(16308,.node [])]),(15798,.node [(16113,.node [])]),(15802,.node [(16113,.node [])]),(15846,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16113,.node []),(16294,.node []),(16308,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1564 : Common74.tested7 word24_1564 [7916, 7006, 9661, 11627, 15003, 12167, 5751, 511] 66 tree24_1564 = true := by decide +kernel

def word24_1565 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 200, 165, 198]
def tree24_1565 : Cert := .node [(8177,.node [(16174,.node [])]),(8184,.node [(14031,.node []),(16167,.node []),(16199,.node [])]),(14031,.node []),(14310,.node [(16217,.node [])]),(14321,.node [(16174,.node [])]),(14324,.node [(15827,.node [])]),(14328,.node [(15827,.node []),(16143,.node []),(16167,.node []),(16199,.node [])]),(15610,.node [(16213,.node [])]),(15795,.node [(15965,.node []),(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15802,.node [(16205,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15827,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15857,.node [(16174,.node [])]),(15858,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15864,.node [(16143,.node []),(16167,.node []),(16199,.node []),(16213,.node [])]),(15919,.node []),(15951,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16143,.node []),(16167,.node []),(16174,.node []),(16199,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1565 : Common74.tested7 word24_1565 [12012, 7006, 3517, 13675, 15003, 12167, 5751, 511] 66 tree24_1565 = true := by decide +kernel

def word24_1566 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 200, 166, 197]
def tree24_1566 : Cert := .node [(8115,.node []),(8122,.node [(16213,.node [])]),(8147,.node []),(12273,.node []),(12280,.node [(14031,.node []),(14291,.node [])]),(14031,.node []),(14259,.node [(16344,.node [])]),(14262,.node [(16217,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(14266,.node [(16205,.node []),(16213,.node []),(16337,.node [])]),(14291,.node [(15348,.node []),(15352,.node []),(16312,.node [])]),(15345,.node []),(15348,.node [(15827,.node [])]),(15352,.node [(15827,.node [])]),(15795,.node [(15965,.node [])]),(15802,.node [(16205,.node []),(16213,.node [])]),(15827,.node []),(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1566 : Common74.tested7 word24_1566 [7916, 11102, 3517, 13675, 15003, 12167, 5751, 511] 66 tree24_1566 = true := by decide +kernel

def word24_1567 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 146, 224, 142, 197]
def tree24_1567 : Cert := .node [(16369,.node []),(16370,.node []),(8177,.node []),(8178,.node []),(12211,.node []),(12214,.node [(16329,.node [])]),(12243,.node [(14328,.node [])]),(12262,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(14074,.node []),(14266,.node []),(14321,.node []),(14322,.node []),(14328,.node [(15827,.node [])]),(15286,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15795,.node [(16344,.node [])]),(15798,.node [(16217,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16113,.node []),(16114,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16305,.node []),(16306,.node []),(16329,.node []),(16337,.node []),(16338,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1567 : Common74.tested7 word24_1567 [7916, 11102, 3517, 11627, 15003, 14215, 5751, 511] 66 tree24_1567 = true := by decide +kernel

def word24_1568 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 161, 200, 150, 198]
def tree24_1568 : Cert := .node [(7887,.node [(14328,.node [])]),(8166,.node []),(8177,.node [(16143,.node []),(16174,.node [])]),(8180,.node []),(14031,.node []),(14310,.node []),(14321,.node [(16174,.node [])]),(14324,.node [(15827,.node [])]),(14328,.node [(15827,.node []),(16143,.node []),(16167,.node []),(16199,.node [])]),(15567,.node []),(15795,.node [(16236,.node [])]),(15798,.node []),(15827,.node [(16236,.node [])]),(15846,.node []),(15857,.node [(16174,.node [])]),(15858,.node [(16205,.node [])]),(15860,.node []),(15919,.node []),(15951,.node []),(15981,.node []),(15982,.node []),(16143,.node []),(16167,.node []),(16174,.node []),(16199,.node []),(16205,.node []),(16213,.node []),(16229,.node []),(16230,.node []),(16236,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1568 : Common74.tested7 word24_1568 [15084, 3934, 3517, 13675, 11931, 15239, 5751, 511] 66 tree24_1568 = true := by decide +kernel

def word24_1569 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 161, 208, 142, 198]
def tree24_1569 : Cert := .node [(8166,.node []),(8177,.node [(11983,.node []),(15567,.node []),(15610,.node [])]),(8180,.node [(15610,.node [])]),(11983,.node [(15857,.node []),(16241,.node [])]),(12262,.node []),(12273,.node [(15567,.node [])]),(12276,.node []),(15567,.node [(16241,.node [])]),(15610,.node [(16213,.node [])]),(15795,.node [(15982,.node []),(15996,.node [])]),(15798,.node [(15993,.node [])]),(15827,.node [(15981,.node []),(15996,.node [])]),(15846,.node []),(15857,.node []),(15858,.node [(15965,.node [])]),(15860,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16213,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1569 : Common74.tested7 word24_1569 [15084, 3934, 3517, 11627, 13979, 15239, 5751, 511] 66 tree24_1569 = true := by decide +kernel

def word24_1570 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 162, 200, 149, 198]
def tree24_1570 : Cert := .node [(8115,.node [(15996,.node [])]),(8147,.node []),(8177,.node []),(8178,.node []),(8180,.node [(15931,.node [])]),(14074,.node []),(14259,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(14266,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(14291,.node [(15860,.node []),(16236,.node [])]),(14321,.node [(16186,.node [])]),(14322,.node [(16205,.node [])]),(14324,.node [(15827,.node []),(15931,.node []),(16155,.node []),(16179,.node []),(16186,.node [])]),(14328,.node [(15827,.node []),(16179,.node [])]),(15795,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15798,.node [(15963,.node []),(15965,.node []),(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(15827,.node [(15996,.node []),(16236,.node []),(16244,.node []),(16248,.node [])]),(15846,.node [(15965,.node []),(16217,.node [])]),(15857,.node [(16186,.node [])]),(15858,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15860,.node [(15931,.node []),(15963,.node []),(16155,.node []),(16179,.node []),(16186,.node []),(16211,.node []),(16217,.node [])]),(15931,.node []),(15963,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16155,.node []),(16179,.node []),(16186,.node []),(16205,.node []),(16211,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16236,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_1570 : Common74.tested7 word24_1570 [12012, 7006, 3517, 13675, 11931, 15239, 5751, 511] 66 tree24_1570 = true := by decide +kernel

def word24_1571 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 162, 200, 150, 197]
def tree24_1571 : Cert := .node [(8115,.node [(16205,.node [])]),(8118,.node [(16217,.node [])]),(8147,.node []),(12273,.node []),(12276,.node [(14291,.node [])]),(14031,.node [(15352,.node []),(15798,.node [])]),(14259,.node [(16340,.node [])]),(14262,.node [(16217,.node []),(16337,.node [])]),(14266,.node [(16085,.node []),(16205,.node []),(16213,.node []),(16337,.node []),(16340,.node [])]),(14291,.node [(15348,.node []),(15352,.node []),(16308,.node [])]),(15345,.node []),(15348,.node [(15827,.node [])]),(15352,.node [(15827,.node [])]),(15795,.node []),(15798,.node [(15965,.node []),(16217,.node [])]),(15827,.node []),(15965,.node []),(16085,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_1571 : Common74.tested7 word24_1571 [7916, 11102, 3517, 13675, 11931, 15239, 5751, 511] 66 tree24_1571 = true := by decide +kernel

def word24_1572 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 162, 208, 142, 197]
def tree24_1572 : Cert := .node [(16369,.node []),(16372,.node []),(8118,.node []),(8166,.node []),(8177,.node [(11983,.node []),(15567,.node [])]),(8178,.node [(11983,.node []),(15567,.node [])]),(8180,.node []),(11983,.node [(15857,.node []),(16241,.node []),(16368,.node [])]),(12273,.node [(15098,.node []),(15567,.node []),(16030,.node []),(16078,.node []),(16090,.node []),(16092,.node [])]),(12276,.node [(15098,.node []),(16090,.node [])]),(14074,.node []),(14262,.node []),(14266,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15098,.node [(15857,.node []),(15860,.node []),(16213,.node [])]),(15345,.node []),(15348,.node []),(15352,.node []),(15567,.node [(16241,.node []),(16368,.node [])]),(15857,.node [(16030,.node []),(16078,.node []),(16090,.node []),(16092,.node [])]),(15860,.node [(16090,.node [])]),(15965,.node []),(16030,.node []),(16054,.node []),(16077,.node []),(16078,.node []),(16085,.node []),(16090,.node []),(16092,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16308,.node []),(16329,.node []),(16332,.node []),(16337,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1572 : Common74.tested7 word24_1572 [7916, 11102, 3517, 11627, 13979, 15239, 5751, 511] 66 tree24_1572 = true := by decide +kernel

def word24_1573 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 164, 200, 147, 198]
def tree24_1573 : Cert := .node [(8177,.node []),(14321,.node []),(14328,.node [(15827,.node []),(16167,.node [])]),(15567,.node []),(15610,.node []),(15795,.node []),(15798,.node [(16241,.node [])]),(15802,.node [(16241,.node [])]),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node [(16167,.node [])]),(16167,.node []),(16241,.node [])]
theorem cert24_1573 : Common74.tested7 word24_1573 [12012, 3934, 6589, 13675, 11931, 15239, 5751, 511] 66 tree24_1573 = true := by decide +kernel

def word24_1574 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 164, 200, 150, 195]
def tree24_1574 : Cert := .node [(15098,.node []),(15286,.node []),(15290,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node [(16167,.node [])]),(15798,.node []),(15802,.node []),(16167,.node []),(16294,.node []),(16308,.node [])]
theorem cert24_1574 : Common74.tested7 word24_1574 [7916, 3934, 10685, 13675, 11931, 15239, 5751, 511] 66 tree24_1574 = true := by decide +kernel

def word24_1575 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 164, 208, 139, 198]
def tree24_1575 : Cert := .node [(16369,.node []),(8177,.node [(15098,.node []),(16174,.node [])]),(12273,.node []),(14321,.node [(16174,.node [])]),(14328,.node [(15827,.node [])]),(15098,.node []),(15286,.node [(16241,.node [])]),(15290,.node [(16241,.node [])]),(15334,.node []),(15345,.node [(16174,.node [])]),(15346,.node []),(15348,.node []),(15352,.node []),(15795,.node []),(15798,.node []),(15802,.node []),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16113,.node []),(16174,.node [(16337,.node [])]),(16241,.node [(16270,.node [])]),(16270,.node []),(16294,.node []),(16298,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1575 : Common74.tested7 word24_1575 [12012, 3934, 6589, 11627, 13979, 15239, 5751, 511] 66 tree24_1575 = true := by decide +kernel

def word24_1576 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 164, 208, 142, 195]
def tree24_1576 : Cert := .node [(8177,.node []),(14321,.node []),(14328,.node []),(15098,.node [(15860,.node [])]),(15286,.node []),(15290,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15798,.node [(16113,.node [])]),(15802,.node [(16113,.node [])]),(15846,.node []),(15858,.node []),(15860,.node []),(16113,.node []),(16174,.node []),(16270,.node []),(16294,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1576 : Common74.tested7 word24_1576 [7916, 3934, 10685, 11627, 13979, 15239, 5751, 511] 66 tree24_1576 = true := by decide +kernel

def word24_1577 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 168, 196, 147, 198]
def tree24_1577 : Cert := .node [(8177,.node [(15846,.node [])]),(14321,.node [(15846,.node [])]),(14328,.node [(15846,.node [])]),(15610,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16241,.node [])]
theorem cert24_1577 : Common74.tested7 word24_1577 [12012, 3934, 5565, 14699, 11931, 15239, 5751, 511] 66 tree24_1577 = true := by decide +kernel

def word24_1578 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 168, 196, 150, 195]
def tree24_1578 : Cert := .node [(16369,.node []),(8177,.node []),(12273,.node [(15846,.node [])]),(14321,.node []),(14328,.node []),(15098,.node []),(15286,.node []),(15290,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15610,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16113,.node []),(16241,.node []),(16294,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1578 : Common74.tested7 word24_1578 [7916, 3934, 9661, 14699, 11931, 15239, 5751, 511] 66 tree24_1578 = true := by decide +kernel

def word24_1579 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 140, 176, 196, 139, 198]
def tree24_1579 : Cert := .node [(8118,.node []),(8122,.node []),(8177,.node [(16174,.node [])]),(8178,.node []),(14074,.node []),(14262,.node []),(14266,.node []),(14321,.node [(16174,.node [])]),(14322,.node []),(14328,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15934,.node []),(16174,.node []),(16182,.node []),(16186,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_1579 : Common74.tested7 word24_1579 [12012, 3934, 5565, 11627, 15003, 15239, 5751, 511] 66 tree24_1579 = true := by decide +kernel

def word24_1580 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 145, 164, 200, 142, 198]
def tree24_1580 : Cert := .node [(8115,.node [(15996,.node [])]),(8122,.node []),(8177,.node [(15934,.node [])]),(8184,.node []),(12211,.node [(15965,.node []),(15996,.node [])]),(12218,.node []),(12273,.node [(15903,.node []),(15934,.node [])]),(12280,.node []),(14259,.node [(15996,.node []),(16248,.node [])]),(14262,.node [(15993,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]),(14266,.node [(16241,.node [])]),(14321,.node [(15934,.node []),(16186,.node [])]),(14324,.node [(15931,.node []),(16155,.node []),(16179,.node []),(16186,.node [])]),(14328,.node [(16179,.node [])]),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16155,.node []),(16179,.node []),(16186,.node []),(16217,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1580 : Common74.tested7 word24_1580 [15596, 3934, 3005, 10091, 15515, 15239, 5751, 511] 66 tree24_1580 = true := by decide +kernel

def word24_1581 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 146, 164, 200, 141, 198]
def tree24_1581 : Cert := .node [(12211,.node [(15965,.node [])]),(12218,.node [(16213,.node [])]),(12243,.node []),(14031,.node []),(15098,.node [(16213,.node [])]),(15283,.node []),(15290,.node [(16205,.node []),(16213,.node [])]),(15315,.node []),(15345,.node [(16174,.node [])]),(15346,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15352,.node [(16143,.node []),(16167,.node []),(16199,.node []),(16213,.node [])]),(15567,.node []),(15846,.node [(16217,.node [])]),(15857,.node [(16174,.node [])]),(15860,.node [(15919,.node [])]),(15864,.node [(16167,.node []),(16199,.node [])]),(15919,.node []),(15951,.node []),(15965,.node []),(16043,.node []),(16075,.node []),(16143,.node []),(16167,.node [(16344,.node [])]),(16174,.node [(16337,.node [])]),(16199,.node [(16312,.node [])]),(16205,.node []),(16213,.node [(16298,.node [])]),(16217,.node []),(16267,.node []),(16291,.node []),(16298,.node []),(16305,.node []),(16312,.node []),(16323,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1581 : Common74.tested7 word24_1581 [12012, 7518, 3005, 10091, 15515, 15239, 5751, 511] 66 tree24_1581 = true := by decide +kernel

def part24_070 : List (List Nat) := [word24_1552,word24_1553,word24_1554,word24_1555,word24_1556,word24_1557,word24_1558,word24_1559,word24_1560,word24_1561,word24_1562,word24_1563,word24_1564,word24_1565,word24_1566,word24_1567,word24_1568,word24_1569,word24_1570,word24_1571,word24_1572,word24_1573,word24_1574,word24_1575,word24_1576,word24_1577,word24_1578,word24_1579,word24_1580,word24_1581]
theorem done24_070 (U : List Nat) (h : U ∈ part24_070) : fastFinish U = false := by
  simp only [part24_070,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1552
  · exact Common74.sound _ _ _ _ cert24_1553
  · exact Common74.sound _ _ _ _ cert24_1554
  · exact Common74.sound _ _ _ _ cert24_1555
  · exact Common74.sound _ _ _ _ cert24_1556
  · exact Common74.sound _ _ _ _ cert24_1557
  · exact Common74.sound _ _ _ _ cert24_1558
  · exact Common74.sound _ _ _ _ cert24_1559
  · exact Common74.sound _ _ _ _ cert24_1560
  · exact Common74.sound _ _ _ _ cert24_1561
  · exact Common74.sound _ _ _ _ cert24_1562
  · exact Common74.sound _ _ _ _ cert24_1563
  · exact Common74.sound _ _ _ _ cert24_1564
  · exact Common74.sound _ _ _ _ cert24_1565
  · exact Common74.sound _ _ _ _ cert24_1566
  · exact Common74.sound _ _ _ _ cert24_1567
  · exact Common74.sound _ _ _ _ cert24_1568
  · exact Common74.sound _ _ _ _ cert24_1569
  · exact Common74.sound _ _ _ _ cert24_1570
  · exact Common74.sound _ _ _ _ cert24_1571
  · exact Common74.sound _ _ _ _ cert24_1572
  · exact Common74.sound _ _ _ _ cert24_1573
  · exact Common74.sound _ _ _ _ cert24_1574
  · exact Common74.sound _ _ _ _ cert24_1575
  · exact Common74.sound _ _ _ _ cert24_1576
  · exact Common74.sound _ _ _ _ cert24_1577
  · exact Common74.sound _ _ _ _ cert24_1578
  · exact Common74.sound _ _ _ _ cert24_1579
  · exact Common74.sound _ _ _ _ cert24_1580
  · exact Common74.sound _ _ _ _ cert24_1581
end Phase75
#print axioms Phase75.done24_070
