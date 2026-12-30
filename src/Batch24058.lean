module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1211 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 193, 226]
def tree24_1211 : Cert := .node [(14324,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1211 : Common74.tested7 word24_1211 [11756, 7006, 14013, 15467, 13211, 8071, 3703, 511] 65 tree24_1211 = true := by decide +kernel

def word24_1212 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 193, 230]
def tree24_1212 : Cert := .node [(14324,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1212 : Common74.tested7 word24_1212 [11756, 7006, 5821, 15467, 13211, 8071, 3703, 511] 66 tree24_1212 = true := by decide +kernel

def word24_1213 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 194, 165]
def tree24_1213 : Cert := .node [(15225,.node []),(15348,.node []),(15352,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1213 : Common74.tested7 word24_1213 [7660, 11102, 5821, 15467, 13211, 8071, 11895, 511] 65 tree24_1213 = true := by decide +kernel

def word24_1214 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 194, 196]
def tree24_1214 : Cert := .node []
theorem cert24_1214 : Common74.tested7 word24_1214 [15852, 11102, 5821, 15467, 13211, 16263, 3703, 511] 64 tree24_1214 = true := by decide +kernel

def word24_1215 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 194, 197]
def tree24_1215 : Cert := .node [(15098,.node []),(15225,.node []),(15348,.node []),(15352,.node []),(16090,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1215 : Common74.tested7 word24_1215 [7660, 11102, 5821, 15467, 13211, 16263, 3703, 511] 65 tree24_1215 = true := by decide +kernel

def word24_1216 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 194, 225]
def tree24_1216 : Cert := .node [(14322,.node []),(15338,.node []),(15346,.node []),(15348,.node []),(16306,.node []),(16330,.node []),(16338,.node [])]
theorem cert24_1216 : Common74.tested7 word24_1216 [7660, 11102, 14013, 15467, 13211, 8071, 3703, 511] 65 tree24_1216 = true := by decide +kernel

def word24_1217 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 194, 228]
def tree24_1217 : Cert := .node [(14322,.node []),(15346,.node []),(15348,.node []),(16306,.node []),(16338,.node [])]
theorem cert24_1217 : Common74.tested7 word24_1217 [15852, 11102, 5821, 15467, 13211, 8071, 3703, 511] 65 tree24_1217 = true := by decide +kernel

def word24_1218 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 194, 229]
def tree24_1218 : Cert := .node [(14322,.node []),(15098,.node []),(15225,.node []),(15338,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(16090,.node []),(16217,.node []),(16306,.node []),(16330,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_1218 : Common74.tested7 word24_1218 [7660, 11102, 5821, 15467, 13211, 8071, 3703, 511] 66 tree24_1218 = true := by decide +kernel

def word24_1219 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 195, 228]
def tree24_1219 : Cert := .node [(14074,.node [(15798,.node []),(15829,.node [])]),(14201,.node [(15798,.node []),(15829,.node [])]),(14262,.node []),(14310,.node [(16185,.node [])]),(14314,.node [(15829,.node [])]),(14322,.node [(15829,.node [])]),(14324,.node []),(14328,.node [(15798,.node []),(15829,.node [])]),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node [(16058,.node [])]),(16058,.node []),(16185,.node []),(16188,.node []),(16284,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1219 : Common74.tested7 word24_1219 [11756, 11102, 5821, 15467, 13211, 8071, 3703, 511] 66 tree24_1219 = true := by decide +kernel

def word24_1220 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 198, 225]
def tree24_1220 : Cert := .node [(14262,.node []),(14310,.node []),(14313,.node []),(14314,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(15317,.node []),(15333,.node []),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16297,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1220 : Common74.tested7 word24_1220 [7660, 11102, 9917, 15467, 13211, 8071, 3703, 511] 66 tree24_1220 = true := by decide +kernel

def word24_1221 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 224, 195]
def tree24_1221 : Cert := .node [(14262,.node []),(14310,.node []),(14322,.node []),(14324,.node []),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16306,.node []),(16308,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1221 : Common74.tested7 word24_1221 [7660, 7006, 14013, 15467, 13211, 12167, 3703, 511] 65 tree24_1221 = true := by decide +kernel

def word24_1222 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 224, 198]
def tree24_1222 : Cert := .node [(14262,.node []),(14310,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(15317,.node []),(15333,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1222 : Common74.tested7 word24_1222 [15852, 7006, 5821, 15467, 13211, 12167, 3703, 511] 65 tree24_1222 = true := by decide +kernel

def word24_1223 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 148, 224, 199]
def tree24_1223 : Cert := .node [(14262,.node []),(14310,.node []),(14321,.node []),(14322,.node [(15829,.node [])]),(14324,.node []),(15317,.node []),(15333,.node []),(15345,.node [(15798,.node [])]),(15346,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1223 : Common74.tested7 word24_1223 [7660, 7006, 5821, 15467, 13211, 12167, 3703, 511] 66 tree24_1223 = true := by decide +kernel

def word24_1224 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 86]
def tree24_1224 : Cert := .node []
theorem cert24_1224 : Common74.tested7 word24_1224 [11756, 7006, 5821, 15467, 7067, 14215, 3703, 8703] 65 tree24_1224 = true := by decide +kernel

def word24_1225 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 150]
def tree24_1225 : Cert := .node []
theorem cert24_1225 : Common74.tested7 word24_1225 [11756, 7006, 5821, 15467, 7067, 14215, 11895, 511] 65 tree24_1225 = true := by decide +kernel

def word24_1226 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 198]
def tree24_1226 : Cert := .node [(14324,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1226 : Common74.tested7 word24_1226 [11756, 7006, 5821, 15467, 15259, 14215, 3703, 511] 65 tree24_1226 = true := by decide +kernel

def word24_1227 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 208]
def tree24_1227 : Cert := .node []
theorem cert24_1227 : Common74.tested7 word24_1227 [11756, 15198, 14013, 15467, 7067, 14215, 3703, 511] 64 tree24_1227 = true := by decide +kernel

def word24_1228 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 210]
def tree24_1228 : Cert := .node [(15348,.node [])]
theorem cert24_1228 : Common74.tested7 word24_1228 [11756, 7006, 14013, 15467, 7067, 14215, 3703, 511] 65 tree24_1228 = true := by decide +kernel

def word24_1229 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 212]
def tree24_1229 : Cert := .node [(14324,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1229 : Common74.tested7 word24_1229 [11756, 15198, 5821, 15467, 7067, 14215, 3703, 511] 65 tree24_1229 = true := by decide +kernel

def word24_1230 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 193, 214]
def tree24_1230 : Cert := .node [(14324,.node []),(15348,.node []),(15798,.node []),(15829,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1230 : Common74.tested7 word24_1230 [11756, 7006, 5821, 15467, 7067, 14215, 3703, 511] 66 tree24_1230 = true := by decide +kernel

def word24_1231 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 194, 85]
def tree24_1231 : Cert := .node [(14322,.node []),(15225,.node []),(15348,.node []),(15352,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1231 : Common74.tested7 word24_1231 [7660, 11102, 5821, 15467, 7067, 14215, 3703, 8703] 65 tree24_1231 = true := by decide +kernel

def word24_1232 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 194, 149]
def tree24_1232 : Cert := .node [(14322,.node []),(15225,.node []),(15348,.node []),(15352,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1232 : Common74.tested7 word24_1232 [7660, 11102, 5821, 15467, 7067, 14215, 11895, 511] 65 tree24_1232 = true := by decide +kernel

def word24_1233 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 194, 197]
def tree24_1233 : Cert := .node [(15225,.node []),(15348,.node []),(15352,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1233 : Common74.tested7 word24_1233 [7660, 11102, 5821, 15467, 15259, 14215, 3703, 511] 65 tree24_1233 = true := by decide +kernel

def word24_1234 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 194, 209]
def tree24_1234 : Cert := .node [(14322,.node [(15225,.node [])]),(15151,.node []),(15225,.node []),(15334,.node []),(15338,.node []),(15348,.node []),(15352,.node []),(16330,.node []),(16344,.node [])]
theorem cert24_1234 : Common74.tested7 word24_1234 [7660, 11102, 14013, 15467, 7067, 14215, 3703, 511] 65 tree24_1234 = true := by decide +kernel

def word24_1235 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 194, 212]
def tree24_1235 : Cert := .node [(14322,.node []),(15151,.node []),(15334,.node []),(15348,.node [])]
theorem cert24_1235 : Common74.tested7 word24_1235 [15852, 11102, 5821, 15467, 7067, 14215, 3703, 511] 65 tree24_1235 = true := by decide +kernel

def word24_1236 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 194, 213]
def tree24_1236 : Cert := .node [(14322,.node [(15225,.node []),(16217,.node [])]),(15151,.node []),(15225,.node []),(15334,.node [(16217,.node [])]),(15338,.node []),(15348,.node [(16203,.node [])]),(15352,.node []),(16203,.node []),(16217,.node []),(16330,.node []),(16344,.node [])]
theorem cert24_1236 : Common74.tested7 word24_1236 [7660, 11102, 5821, 15467, 7067, 14215, 3703, 511] 66 tree24_1236 = true := by decide +kernel

def word24_1237 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 195, 212]
def tree24_1237 : Cert := .node [(14074,.node [(15151,.node []),(15829,.node [])]),(14201,.node [(15334,.node []),(15348,.node []),(15798,.node []),(16270,.node []),(16294,.node []),(16326,.node []),(16340,.node [])]),(14262,.node []),(14310,.node [(16185,.node [])]),(14314,.node []),(14322,.node []),(14324,.node [(16171,.node [])]),(14328,.node [(15151,.node [])]),(15151,.node []),(15334,.node [(16185,.node [])]),(15348,.node [(16171,.node [])]),(15663,.node []),(15798,.node []),(15829,.node []),(16171,.node [(16340,.node [])]),(16174,.node []),(16185,.node [(16326,.node [])]),(16188,.node []),(16270,.node []),(16284,.node []),(16294,.node []),(16298,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16340,.node [])]
theorem cert24_1237 : Common74.tested7 word24_1237 [11756, 11102, 5821, 15467, 7067, 14215, 3703, 511] 66 tree24_1237 = true := by decide +kernel

def word24_1238 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 197, 210]
def tree24_1238 : Cert := .node [(14321,.node []),(15225,.node []),(15317,.node []),(15333,.node []),(15337,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(16217,.node []),(16305,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1238 : Common74.tested7 word24_1238 [11756, 7006, 9917, 15467, 7067, 14215, 3703, 511] 66 tree24_1238 = true := by decide +kernel

def word24_1239 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 198, 209]
def tree24_1239 : Cert := .node [(14074,.node [(15151,.node [(15829,.node [])]),(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(15829,.node [])]),(14201,.node [(15055,.node [(15798,.node [])]),(15334,.node []),(15348,.node []),(15798,.node []),(16270,.node []),(16294,.node []),(16326,.node []),(16340,.node [])]),(14262,.node [(15225,.node []),(16217,.node [])]),(14310,.node [(15225,.node []),(16185,.node []),(16217,.node [])]),(14313,.node []),(14314,.node []),(14321,.node [(16174,.node [])]),(14322,.node [(15225,.node []),(16217,.node [])]),(14324,.node [(15225,.node []),(16171,.node []),(16203,.node []),(16217,.node [])]),(14328,.node [(15055,.node []),(15151,.node [])]),(15055,.node [(15798,.node [])]),(15151,.node [(15829,.node [])]),(15225,.node [(15798,.node []),(15829,.node []),(16294,.node []),(16326,.node [])]),(15317,.node [(15663,.node [])]),(15333,.node [(15663,.node [])]),(15334,.node [(16185,.node []),(16217,.node [])]),(15337,.node []),(15338,.node []),(15345,.node [(15567,.node []),(15663,.node []),(16078,.node []),(16174,.node [])]),(15348,.node [(15567,.node []),(15663,.node []),(16043,.node []),(16075,.node []),(16171,.node []),(16203,.node [])]),(15352,.node []),(15567,.node []),(15663,.node []),(15798,.node [(16217,.node [])]),(15829,.node []),(16043,.node []),(16075,.node []),(16078,.node []),(16092,.node []),(16171,.node [(16340,.node [])]),(16174,.node [(16337,.node [])]),(16185,.node [(16326,.node [])]),(16188,.node []),(16203,.node [(16308,.node [])]),(16217,.node [(16294,.node [])]),(16270,.node []),(16284,.node []),(16294,.node []),(16297,.node []),(16298,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16326,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_1239 : Common74.tested7 word24_1239 [7660, 11102, 9917, 15467, 7067, 14215, 3703, 511] 66 tree24_1239 = true := by decide +kernel

def word24_1240 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 76, 137, 146, 164, 208, 195]
def tree24_1240 : Cert := .node [(14322,.node []),(15151,.node []),(15334,.node []),(15348,.node [])]
theorem cert24_1240 : Common74.tested7 word24_1240 [7660, 7006, 14013, 15467, 11163, 14215, 3703, 511] 65 tree24_1240 = true := by decide +kernel

def part24_058 : List (List Nat) := [word24_1211,word24_1212,word24_1213,word24_1214,word24_1215,word24_1216,word24_1217,word24_1218,word24_1219,word24_1220,word24_1221,word24_1222,word24_1223,word24_1224,word24_1225,word24_1226,word24_1227,word24_1228,word24_1229,word24_1230,word24_1231,word24_1232,word24_1233,word24_1234,word24_1235,word24_1236,word24_1237,word24_1238,word24_1239,word24_1240]
theorem done24_058 (U : List Nat) (h : U ∈ part24_058) : fastFinish U = false := by
  simp only [part24_058,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1211
  · exact Common74.sound _ _ _ _ cert24_1212
  · exact Common74.sound _ _ _ _ cert24_1213
  · exact Common74.sound _ _ _ _ cert24_1214
  · exact Common74.sound _ _ _ _ cert24_1215
  · exact Common74.sound _ _ _ _ cert24_1216
  · exact Common74.sound _ _ _ _ cert24_1217
  · exact Common74.sound _ _ _ _ cert24_1218
  · exact Common74.sound _ _ _ _ cert24_1219
  · exact Common74.sound _ _ _ _ cert24_1220
  · exact Common74.sound _ _ _ _ cert24_1221
  · exact Common74.sound _ _ _ _ cert24_1222
  · exact Common74.sound _ _ _ _ cert24_1223
  · exact Common74.sound _ _ _ _ cert24_1224
  · exact Common74.sound _ _ _ _ cert24_1225
  · exact Common74.sound _ _ _ _ cert24_1226
  · exact Common74.sound _ _ _ _ cert24_1227
  · exact Common74.sound _ _ _ _ cert24_1228
  · exact Common74.sound _ _ _ _ cert24_1229
  · exact Common74.sound _ _ _ _ cert24_1230
  · exact Common74.sound _ _ _ _ cert24_1231
  · exact Common74.sound _ _ _ _ cert24_1232
  · exact Common74.sound _ _ _ _ cert24_1233
  · exact Common74.sound _ _ _ _ cert24_1234
  · exact Common74.sound _ _ _ _ cert24_1235
  · exact Common74.sound _ _ _ _ cert24_1236
  · exact Common74.sound _ _ _ _ cert24_1237
  · exact Common74.sound _ _ _ _ cert24_1238
  · exact Common74.sound _ _ _ _ cert24_1239
  · exact Common74.sound _ _ _ _ cert24_1240
end Phase75
#print axioms Phase75.done24_058
