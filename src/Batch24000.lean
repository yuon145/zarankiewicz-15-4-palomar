module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0000 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 137, 146, 148, 162, 164]
def tree24_0000 : Cert := .node []
theorem cert24_0000 : Common74.tested7 word24_0000 [15852, 11102, 5821, 15843, 13211, 3703, 15887, 511] 64 tree24_0000 = true := by decide +kernel

def word24_0001 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 137, 146, 148, 162, 165]
def tree24_0001 : Cert := .node [(15317,.node []),(15829,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0001 : Common74.tested7 word24_0001 [7660, 11102, 5821, 15843, 13211, 3703, 15887, 511] 65 tree24_0001 = true := by decide +kernel

def word24_0002 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 137, 146, 148, 162, 173]
def tree24_0002 : Cert := .node [(15317,.node []),(15829,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0002 : Common74.tested7 word24_0002 [7660, 11102, 5821, 7651, 13211, 3703, 15887, 511] 66 tree24_0002 = true := by decide +kernel

def word24_0003 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 137, 146, 148, 163, 172]
def tree24_0003 : Cert := .node [(14262,.node [(15829,.node [])]),(15317,.node []),(15798,.node []),(15829,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0003 : Common74.tested7 word24_0003 [11756, 11102, 5821, 7651, 13211, 3703, 15887, 511] 66 tree24_0003 = true := by decide +kernel

def word24_0004 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 137, 146, 164, 142, 177]
def tree24_0004 : Cert := .node [(16249,.node []),(16310,.node []),(8057,.node []),(8118,.node []),(12153,.node []),(12214,.node []),(14074,.node [(15317,.node [(15567,.node []),(15663,.node [])]),(15567,.node []),(15663,.node []),(15829,.node []),(16337,.node []),(16340,.node [])]),(14201,.node [(15286,.node []),(15798,.node []),(15829,.node []),(16278,.node []),(16294,.node []),(16326,.node []),(16338,.node []),(16340,.node [])]),(14262,.node [(15225,.node []),(15737,.node []),(15829,.node []),(16217,.node []),(16233,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(15225,.node [(15610,.node []),(15798,.node []),(16054,.node []),(16102,.node []),(16114,.node []),(16116,.node []),(16294,.node [])]),(15286,.node [(15610,.node []),(15737,.node []),(15993,.node []),(16105,.node []),(16113,.node []),(16120,.node []),(16233,.node [])]),(15317,.node [(15567,.node []),(15610,.node []),(15663,.node []),(16114,.node []),(16120,.node [])]),(15567,.node []),(15610,.node []),(15663,.node []),(15737,.node [(16054,.node []),(16278,.node [])]),(15798,.node [(15993,.node []),(16217,.node [])]),(15829,.node []),(15993,.node [(16278,.node []),(16294,.node []),(16326,.node []),(16338,.node []),(16340,.node [])]),(16054,.node [(16217,.node []),(16233,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(16102,.node [(16185,.node []),(16217,.node [])]),(16105,.node [(16182,.node []),(16278,.node [])]),(16113,.node [(16278,.node [])]),(16114,.node [(16217,.node [])]),(16116,.node [(16217,.node [])]),(16120,.node [(16278,.node [])]),(16182,.node [(16329,.node [])]),(16185,.node [(16326,.node [])]),(16217,.node [(16294,.node [])]),(16230,.node []),(16233,.node [(16278,.node [])]),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node []),(16278,.node []),(16294,.node []),(16297,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16329,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0004 : Common74.tested7 word24_0004 [7660, 11102, 9917, 11747, 7067, 5751, 15887, 511] 66 tree24_0004 = true := by decide +kernel

def word24_0005 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 137, 146, 164, 149, 170]
def tree24_0005 : Cert := .node [(8057,.node []),(12214,.node []),(14074,.node [(15829,.node [])]),(15317,.node [(15610,.node [])]),(15610,.node []),(15737,.node []),(15798,.node []),(15829,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16120,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0005 : Common74.tested7 word24_0005 [11756, 7006, 9917, 7651, 11163, 5751, 15887, 511] 66 tree24_0005 = true := by decide +kernel

def word24_0006 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 140, 145, 161, 54]
def tree24_0006 : Cert := .node []
theorem cert24_0006 : Common74.tested7 word24_0006 [10220, 7518, 6845, 14819, 6043, 3703, 15887, 8703] 65 tree24_0006 = true := by decide +kernel

def word24_0007 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 140, 145, 161, 150]
def tree24_0007 : Cert := .node [(12026,.node []),(12153,.node []),(15098,.node [(15829,.node [])]),(15286,.node [(15737,.node [])]),(15737,.node []),(15829,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16241,.node []),(16242,.node []),(16248,.node []),(16305,.node []),(16306,.node []),(16312,.node []),(16337,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_0007 : Common74.tested7 word24_0007 [10220, 7518, 6845, 14819, 6043, 11895, 15887, 511] 65 tree24_0007 = true := by decide +kernel

def word24_0008 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 140, 145, 161, 182]
def tree24_0008 : Cert := .node [(12026,.node [(14293,.node [])]),(12153,.node [(14262,.node [])]),(14262,.node []),(14293,.node []),(15098,.node [(15829,.node [])]),(15286,.node [(15737,.node [])]),(15737,.node []),(15829,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16120,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0008 : Common74.tested7 word24_0008 [10220, 7518, 6845, 14819, 6043, 3703, 15887, 511] 66 tree24_0008 = true := by decide +kernel

def word24_0009 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 140, 145, 163, 180]
def tree24_0009 : Cert := .node [(16122,.node []),(7930,.node []),(12026,.node [(14293,.node [])]),(12153,.node [(14262,.node [])]),(14074,.node [(15829,.node [])]),(14262,.node [(15610,.node []),(15737,.node []),(16241,.node []),(16248,.node [])]),(14293,.node [(15610,.node []),(15994,.node []),(16106,.node [])]),(15098,.node [(15737,.node []),(15829,.node [])]),(15286,.node [(15737,.node []),(15829,.node [])]),(15610,.node []),(15737,.node [(16306,.node []),(16308,.node [])]),(15829,.node [(16058,.node []),(16106,.node []),(16298,.node []),(16306,.node []),(16312,.node [])]),(15994,.node []),(16058,.node []),(16090,.node []),(16106,.node [(16337,.node []),(16340,.node [])]),(16113,.node [(16330,.node [])]),(16114,.node []),(16116,.node [(16330,.node [])]),(16120,.node []),(16234,.node [(16305,.node []),(16308,.node [])]),(16241,.node [(16298,.node [])]),(16242,.node []),(16244,.node [(16298,.node [])]),(16248,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0009 : Common74.tested7 word24_0009 [10220, 11614, 6845, 14819, 6043, 3703, 15887, 511] 66 tree24_0009 = true := by decide +kernel

def word24_0010 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 140, 145, 166, 177]
def tree24_0010 : Cert := .node [(12026,.node [(14293,.node [])]),(12153,.node [(14262,.node [])]),(14262,.node [(15098,.node []),(15225,.node []),(15610,.node []),(15737,.node [])]),(14293,.node [(15098,.node []),(15225,.node []),(15610,.node []),(15737,.node [])]),(15098,.node [(15829,.node []),(16337,.node []),(16340,.node [])]),(15225,.node []),(15286,.node [(15737,.node [])]),(15610,.node []),(15737,.node [(16306,.node []),(16308,.node [])]),(15829,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_0010 : Common74.tested7 word24_0010 [6124, 11614, 10941, 14819, 6043, 3703, 15887, 511] 66 tree24_0010 = true := by decide +kernel

def word24_0011 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 145, 164, 141, 178]
def tree24_0011 : Cert := .node [(16249,.node []),(8057,.node []),(12026,.node []),(12153,.node []),(12214,.node [(16217,.node [])]),(14074,.node [(15317,.node [])]),(14201,.node [(15286,.node [])]),(15225,.node []),(15286,.node [(15993,.node [])]),(15317,.node []),(15737,.node []),(15829,.node []),(15993,.node []),(16105,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16120,.node []),(16185,.node []),(16217,.node []),(16233,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node []),(16297,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0011 : Common74.tested7 word24_0011 [11244, 7518, 9917, 11747, 7067, 5751, 15887, 511] 66 tree24_0011 = true := by decide +kernel

def word24_0012 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 145, 164, 142, 177]
def tree24_0012 : Cert := .node [(8118,.node [(15737,.node [])]),(12153,.node [(15286,.node [])]),(14074,.node [(15317,.node []),(15829,.node []),(16337,.node []),(16340,.node [])]),(14201,.node [(15286,.node [])]),(14262,.node [(15737,.node [])]),(15286,.node [(15737,.node [])]),(15317,.node []),(15737,.node []),(15829,.node []),(16113,.node []),(16116,.node []),(16241,.node []),(16244,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_0012 : Common74.tested7 word24_0012 [7148, 11614, 9917, 11747, 7067, 5751, 15887, 511] 66 tree24_0012 = true := by decide +kernel

def word24_0013 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 145, 164, 156, 163]
def tree24_0013 : Cert := .node [(16122,.node []),(7930,.node [(15286,.node []),(15317,.node [])]),(8057,.node [(15286,.node [])]),(12026,.node [(15737,.node []),(15829,.node [])]),(12214,.node [(15737,.node [])]),(14074,.node []),(15098,.node [(15829,.node [])]),(15286,.node [(15737,.node []),(16241,.node []),(16248,.node [])]),(15317,.node [(15610,.node []),(15994,.node []),(16106,.node [])]),(15610,.node []),(15737,.node [(16306,.node []),(16308,.node [])]),(15829,.node [(16058,.node []),(16106,.node [])]),(15994,.node []),(16058,.node []),(16090,.node []),(16106,.node [(16337,.node []),(16340,.node [])]),(16113,.node [(16330,.node [])]),(16114,.node []),(16116,.node [(16330,.node [])]),(16120,.node []),(16234,.node [(16305,.node []),(16308,.node [])]),(16241,.node [(16298,.node [])]),(16242,.node []),(16244,.node [(16298,.node [])]),(16248,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0013 : Common74.tested7 word24_0013 [7148, 7518, 9917, 11747, 11163, 5751, 15887, 511] 66 tree24_0013 = true := by decide +kernel

def word24_0014 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 138, 148, 164, 147, 169]
def tree24_0014 : Cert := .node [(16310,.node []),(7930,.node []),(8118,.node []),(12214,.node []),(14074,.node []),(14262,.node []),(15286,.node []),(15798,.node []),(16054,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16120,.node []),(16182,.node []),(16278,.node []),(16294,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node [])]
theorem cert24_0014 : Common74.tested7 word24_0014 [4076, 11614, 12989, 7651, 11163, 5751, 15887, 511] 66 tree24_0014 = true := by decide +kernel

def word24_0015 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 100, 146, 148, 162, 141, 169]
def tree24_0015 : Cert := .node [(16341,.node []),(8149,.node []),(12245,.node []),(14293,.node []),(15317,.node []),(15829,.node []),(16085,.node []),(16213,.node []),(16277,.node []),(16325,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0015 : Common74.tested7 word24_0015 [4076, 13662, 10941, 4067, 14747, 5751, 15887, 511] 66 tree24_0015 = true := by decide +kernel

def word24_0016 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 148, 162, 101, 172]
def tree24_0016 : Cert := .node [(15829,.node []),(15845,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16085,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0016 : Common74.tested7 word24_0016 [12012, 13662, 3005, 7907, 14747, 1911, 12047, 4351] 66 tree24_0016 = true := by decide +kernel

def word24_0017 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 148, 164, 46, 225]
def tree24_0017 : Cert := .node [(15098,.node [(15829,.node [])]),(15283,.node []),(15286,.node [(15849,.node []),(16329,.node [])]),(15315,.node []),(15334,.node []),(15337,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15610,.node []),(15795,.node []),(15827,.node []),(15829,.node [(16058,.node [])]),(15845,.node []),(15849,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16058,.node []),(16085,.node []),(16090,.node []),(16297,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16329,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_0017 : Common74.tested7 word24_0017 [7916, 11614, 9149, 12003, 14747, 1911, 7951, 4351] 66 tree24_0017 = true := by decide +kernel

def word24_0018 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 148, 164, 101, 170]
def tree24_0018 : Cert := .node [(15286,.node []),(15334,.node [(15829,.node [])]),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15829,.node []),(15845,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16054,.node []),(16085,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0018 : Common74.tested7 word24_0018 [12012, 7518, 9149, 7907, 14747, 1911, 12047, 4351] 66 tree24_0018 = true := by decide +kernel

def word24_0019 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 148, 164, 224, 46]
def tree24_0019 : Cert := .node [(15315,.node []),(15795,.node [])]
theorem cert24_0019 : Common74.tested7 word24_0019 [16108, 7518, 5053, 7907, 14747, 1911, 12047, 8447] 65 tree24_0019 = true := by decide +kernel

def word24_0020 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 148, 164, 224, 47]
def tree24_0020 : Cert := .node [(15315,.node []),(15795,.node [])]
theorem cert24_0020 : Common74.tested7 word24_0020 [7916, 7518, 5053, 7907, 14747, 1911, 12047, 8447] 66 tree24_0020 = true := by decide +kernel

def word24_0021 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 148, 224, 46, 165]
def tree24_0021 : Cert := .node [(14300,.node [(15315,.node []),(15795,.node [])]),(15315,.node [(15965,.node [])]),(15610,.node []),(15725,.node []),(15795,.node [(15965,.node []),(16092,.node []),(16332,.node [])]),(15821,.node []),(15827,.node []),(15829,.node [(15934,.node []),(16030,.node [])]),(15845,.node [(15934,.node []),(16030,.node [])]),(15849,.node [(15934,.node [])]),(15857,.node [(15934,.node []),(16030,.node [])]),(15858,.node []),(15860,.node [(15934,.node []),(16030,.node [])]),(15934,.node [(16337,.node [])]),(15965,.node []),(16030,.node []),(16077,.node []),(16078,.node []),(16085,.node []),(16090,.node []),(16092,.node []),(16329,.node []),(16332,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_0021 : Common74.tested7 word24_0021 [7916, 11614, 3005, 12003, 14747, 1911, 14095, 4351] 66 tree24_0021 = true := by decide +kernel

def word24_0022 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 164, 196, 46, 177]
def tree24_0022 : Cert := .node [(8156,.node [(14259,.node [])]),(11983,.node [(13306,.node [])]),(13306,.node [(15783,.node [(15965,.node [])]),(15815,.node []),(15829,.node []),(15965,.node []),(16071,.node []),(16085,.node []),(16323,.node []),(16326,.node []),(16337,.node []),(16340,.node [])]),(14074,.node [(15783,.node []),(15829,.node [])]),(14201,.node [(15846,.node []),(15860,.node []),(16054,.node []),(16294,.node []),(16326,.node []),(16340,.node [])]),(14259,.node [(15860,.node []),(15864,.node []),(16092,.node []),(16340,.node []),(16344,.node [])]),(14262,.node [(15737,.node []),(15849,.node []),(15857,.node []),(15864,.node []),(16217,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(14291,.node [(15860,.node []),(15864,.node []),(16308,.node []),(16312,.node [])]),(14310,.node [(15737,.node []),(16185,.node []),(16217,.node [])]),(14313,.node []),(14321,.node [(15934,.node []),(16030,.node [])]),(14322,.node [(15737,.node []),(15829,.node []),(15965,.node []),(16217,.node [])]),(14324,.node [(15737,.node []),(16217,.node [])]),(14328,.node [(15783,.node []),(15815,.node []),(15829,.node []),(16023,.node [])]),(15610,.node []),(15737,.node [(16023,.node []),(16039,.node []),(16051,.node []),(16054,.node []),(16294,.node [])]),(15783,.node [(15965,.node [])]),(15815,.node []),(15829,.node [(15934,.node [])]),(15845,.node [(15934,.node [])]),(15846,.node [(16185,.node [])]),(15849,.node []),(15857,.node [(15934,.node [])]),(15860,.node [(15934,.node [])]),(15864,.node []),(15934,.node [(16337,.node [])]),(15965,.node []),(16023,.node []),(16030,.node []),(16039,.node []),(16051,.node []),(16054,.node [(16217,.node [])]),(16058,.node []),(16071,.node []),(16077,.node []),(16078,.node []),(16083,.node []),(16085,.node []),(16090,.node []),(16092,.node []),(16185,.node [(16326,.node [])]),(16217,.node [(16294,.node [])]),(16291,.node []),(16294,.node []),(16297,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16323,.node []),(16326,.node []),(16329,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0022 : Common74.tested7 word24_0022 [7916, 11614, 9149, 12003, 7579, 2935, 14095, 4351] 66 tree24_0022 = true := by decide +kernel

def word24_0023 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 146, 164, 196, 53, 170]
def tree24_0023 : Cert := .node [(8156,.node [(14259,.node [])]),(13306,.node [(16023,.node []),(16085,.node [])]),(14074,.node [(15829,.node [])]),(14259,.node [(15740,.node [])]),(14262,.node []),(14291,.node [(15740,.node [])]),(14310,.node []),(14321,.node [(15740,.node [])]),(14322,.node [(15740,.node [])]),(14324,.node [(15931,.node []),(15963,.node [])]),(14328,.node [(15783,.node []),(15815,.node []),(16023,.node [])]),(15610,.node []),(15740,.node [(16023,.node []),(16039,.node []),(16051,.node []),(16054,.node []),(16291,.node [])]),(15783,.node []),(15815,.node []),(15829,.node [(15931,.node [])]),(15836,.node []),(15845,.node [(15931,.node [])]),(15846,.node []),(15857,.node [(15931,.node [])]),(15860,.node [(15931,.node [])]),(15864,.node []),(15931,.node [(16340,.node [])]),(15963,.node [(16308,.node [])]),(16023,.node []),(16039,.node []),(16043,.node []),(16051,.node []),(16054,.node []),(16058,.node []),(16071,.node []),(16075,.node []),(16083,.node []),(16085,.node []),(16090,.node []),(16291,.node []),(16294,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16323,.node []),(16326,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0023 : Common74.tested7 word24_0023 [12012, 7518, 9149, 7907, 11675, 2935, 14095, 4351] 66 tree24_0023 = true := by decide +kernel

def word24_0024 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 148, 162, 164, 30, 225]
def tree24_0024 : Cert := .node [(16122,.node []),(16370,.node []),(6138,.node []),(7930,.node []),(8149,.node []),(8177,.node []),(8178,.node []),(8184,.node []),(12026,.node []),(12274,.node []),(12276,.node []),(14074,.node [(15317,.node []),(16213,.node [])]),(14314,.node [(15317,.node []),(16213,.node [])]),(14322,.node []),(15098,.node []),(15283,.node []),(15315,.node []),(15317,.node [(15610,.node []),(16058,.node [])]),(15337,.node [(15798,.node [])]),(15345,.node []),(15346,.node []),(15610,.node [(16213,.node [])]),(15798,.node [(15993,.node [])]),(15858,.node []),(15993,.node []),(15994,.node []),(16054,.node []),(16058,.node []),(16090,.node []),(16106,.node []),(16114,.node []),(16120,.node []),(16213,.node []),(16241,.node []),(16242,.node []),(16306,.node []),(16308,.node []),(16338,.node []),(16340,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0024 : Common74.tested7 word24_0024 [7916, 11102, 9661, 12003, 11675, 4983, 7951, 4351] 66 tree24_0024 = true := by decide +kernel

def word24_0025 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 148, 162, 164, 78, 177]
def tree24_0025 : Cert := .node [(14330,.node []),(16341,.node []),(16369,.node []),(16376,.node []),(6138,.node []),(7930,.node []),(8149,.node []),(8177,.node []),(8178,.node []),(8184,.node []),(10234,.node []),(12245,.node []),(12261,.node []),(12273,.node []),(12276,.node []),(12280,.node []),(13306,.node [(15829,.node []),(16085,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16325,.node [])]),(13818,.node [(15317,.node []),(16085,.node []),(16213,.node []),(16325,.node [])]),(14031,.node [(15225,.node [(15798,.node [])]),(15345,.node [(15798,.node [])]),(15798,.node [(16248,.node [])]),(15858,.node []),(16248,.node []),(16308,.node [])]),(14074,.node [(15317,.node []),(15829,.node []),(16213,.node []),(16277,.node [])]),(14202,.node [(15829,.node []),(16085,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16325,.node [])]),(14266,.node [(15317,.node []),(15345,.node []),(15993,.node []),(16085,.node []),(16213,.node []),(16241,.node []),(16325,.node [])]),(14293,.node [(15337,.node []),(15610,.node [])]),(14298,.node [(15993,.node []),(16293,.node [])]),(14314,.node [(15317,.node []),(15829,.node []),(16213,.node []),(16277,.node [])]),(14321,.node []),(14322,.node []),(14328,.node []),(15225,.node [(15798,.node [])]),(15317,.node [(15610,.node []),(15858,.node []),(15864,.node [])]),(15337,.node [(15798,.node []),(15829,.node [])]),(15345,.node [(15798,.node [])]),(15352,.node [(15798,.node []),(15829,.node [])]),(15610,.node [(16213,.node [])]),(15798,.node [(15993,.node []),(16241,.node []),(16248,.node [])]),(15829,.node [(16248,.node [])]),(15857,.node []),(15858,.node [(16213,.node [])]),(15864,.node [(16213,.node [])]),(15993,.node []),(16085,.node []),(16105,.node []),(16113,.node []),(16120,.node []),(16213,.node []),(16241,.node []),(16248,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16325,.node []),(16337,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0025 : Common74.tested7 word24_0025 [7916, 11102, 9661, 12003, 7579, 4983, 12047, 4351] 66 tree24_0025 = true := by decide +kernel

def word24_0026 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 148, 162, 164, 101, 154]
def tree24_0026 : Cert := .node [(16369,.node []),(16370,.node []),(16372,.node []),(16376,.node []),(8149,.node []),(8165,.node []),(8177,.node []),(8178,.node []),(8180,.node []),(8184,.node []),(10234,.node []),(12026,.node []),(12273,.node []),(12274,.node []),(12276,.node []),(12280,.node []),(14314,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15225,.node [(15846,.node []),(16054,.node [])]),(15337,.node [(15798,.node [])]),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15798,.node [(15993,.node [])]),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16054,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16120,.node []),(16241,.node []),(16242,.node []),(16244,.node []),(16248,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16337,.node []),(16338,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0026 : Common74.tested7 word24_0026 [12012, 7006, 9661, 7907, 7579, 9079, 12047, 4351] 66 tree24_0026 = true := by decide +kernel

def word24_0027 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 148, 164, 194, 46, 177]
def tree24_0027 : Cert := .node [(13306,.node [(15783,.node []),(15815,.node []),(16085,.node []),(16293,.node []),(16308,.node []),(16325,.node [])]),(14201,.node [(15798,.node []),(15846,.node []),(15858,.node []),(15860,.node [])]),(14293,.node [(14842,.node []),(15290,.node []),(15610,.node []),(15858,.node []),(15864,.node [])]),(14309,.node [(15290,.node []),(15322,.node [])]),(14313,.node [(15798,.node [])]),(14321,.node [(15290,.node []),(15798,.node [])]),(14324,.node [(15290,.node [])]),(14328,.node [(15783,.node []),(15798,.node []),(15815,.node [])]),(14842,.node [(15815,.node []),(16085,.node []),(16325,.node [])]),(15290,.node [(15815,.node []),(16085,.node []),(16325,.node [])]),(15322,.node [(15783,.node []),(15815,.node []),(15845,.node []),(15846,.node []),(16293,.node [])]),(15610,.node []),(15783,.node []),(15798,.node []),(15815,.node []),(15845,.node []),(15846,.node []),(15849,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16085,.node []),(16293,.node []),(16297,.node []),(16308,.node []),(16312,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0027 : Common74.tested7 word24_0027 [7916, 10078, 10685, 12003, 7579, 2935, 14095, 4351] 66 tree24_0027 = true := by decide +kernel

def word24_0028 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 148, 164, 194, 53, 170]
def tree24_0028 : Cert := .node [(13306,.node [(16085,.node []),(16293,.node []),(16325,.node [])]),(14293,.node []),(14309,.node []),(14321,.node [(15740,.node [])]),(14324,.node []),(14328,.node [(15783,.node []),(15815,.node [])]),(15740,.node []),(15783,.node []),(15798,.node []),(15815,.node []),(15845,.node []),(15846,.node []),(15858,.node []),(15860,.node []),(16085,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16340,.node [])]
theorem cert24_0028 : Common74.tested7 word24_0028 [12012, 5982, 10685, 7907, 11675, 2935, 14095, 4351] 66 tree24_0028 = true := by decide +kernel

def word24_0029 : List Nat := [3, 5, 24, 40, 73, 82, 84, 98, 137, 148, 164, 224, 30, 163]
def tree24_0029 : Cert := .node [(8115,.node []),(13306,.node []),(14074,.node []),(14293,.node [(15098,.node []),(15338,.node []),(15610,.node []),(16058,.node [])]),(14321,.node []),(14322,.node []),(14328,.node []),(15098,.node []),(15338,.node []),(15346,.node []),(15610,.node []),(15798,.node []),(15858,.node []),(16054,.node []),(16058,.node []),(16306,.node []),(16308,.node [])]
theorem cert24_0029 : Common74.tested7 word24_0029 [7916, 3934, 10685, 12003, 11675, 4983, 14095, 4351] 66 tree24_0029 = true := by decide +kernel

def part24_000 : List (List Nat) := [word24_0000,word24_0001,word24_0002,word24_0003,word24_0004,word24_0005,word24_0006,word24_0007,word24_0008,word24_0009,word24_0010,word24_0011,word24_0012,word24_0013,word24_0014,word24_0015,word24_0016,word24_0017,word24_0018,word24_0019,word24_0020,word24_0021,word24_0022,word24_0023,word24_0024,word24_0025,word24_0026,word24_0027,word24_0028,word24_0029]
theorem done24_000 (U : List Nat) (h : U ∈ part24_000) : fastFinish U = false := by
  simp only [part24_000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0000
  · exact Common74.sound _ _ _ _ cert24_0001
  · exact Common74.sound _ _ _ _ cert24_0002
  · exact Common74.sound _ _ _ _ cert24_0003
  · exact Common74.sound _ _ _ _ cert24_0004
  · exact Common74.sound _ _ _ _ cert24_0005
  · exact Common74.sound _ _ _ _ cert24_0006
  · exact Common74.sound _ _ _ _ cert24_0007
  · exact Common74.sound _ _ _ _ cert24_0008
  · exact Common74.sound _ _ _ _ cert24_0009
  · exact Common74.sound _ _ _ _ cert24_0010
  · exact Common74.sound _ _ _ _ cert24_0011
  · exact Common74.sound _ _ _ _ cert24_0012
  · exact Common74.sound _ _ _ _ cert24_0013
  · exact Common74.sound _ _ _ _ cert24_0014
  · exact Common74.sound _ _ _ _ cert24_0015
  · exact Common74.sound _ _ _ _ cert24_0016
  · exact Common74.sound _ _ _ _ cert24_0017
  · exact Common74.sound _ _ _ _ cert24_0018
  · exact Common74.sound _ _ _ _ cert24_0019
  · exact Common74.sound _ _ _ _ cert24_0020
  · exact Common74.sound _ _ _ _ cert24_0021
  · exact Common74.sound _ _ _ _ cert24_0022
  · exact Common74.sound _ _ _ _ cert24_0023
  · exact Common74.sound _ _ _ _ cert24_0024
  · exact Common74.sound _ _ _ _ cert24_0025
  · exact Common74.sound _ _ _ _ cert24_0026
  · exact Common74.sound _ _ _ _ cert24_0027
  · exact Common74.sound _ _ _ _ cert24_0028
  · exact Common74.sound _ _ _ _ cert24_0029
end Phase75
#print axioms Phase75.done24_000
