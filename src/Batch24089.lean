module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_2066 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 176, 194, 77, 198]
def tree24_2066 : Cert := .node [(8153,.node []),(8177,.node []),(8178,.node [(15709,.node []),(15821,.node [])]),(14201,.node []),(14297,.node []),(14321,.node []),(14322,.node [(15709,.node []),(15821,.node [])]),(14328,.node []),(15709,.node []),(15821,.node []),(15829,.node []),(15833,.node []),(15857,.node []),(15858,.node []),(16089,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_2066 : Common74.tested7 word24_2066 [12140, 5854, 3517, 11499, 15131, 15239, 1911, 4351] 66 tree24_2066 = true := by decide +kernel

def word24_2067 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 176, 194, 78, 197]
def tree24_2067 : Cert := .node [(12249,.node [(16054,.node [])]),(12273,.node []),(12274,.node [(15709,.node [])]),(14201,.node [(16054,.node [])]),(14202,.node [(15829,.node [])]),(14266,.node [(15709,.node []),(15829,.node []),(16113,.node [])]),(14297,.node [(16054,.node [])]),(14321,.node [(16054,.node [])]),(14322,.node [(15709,.node [])]),(14328,.node [(16054,.node [])]),(15709,.node [(16054,.node []),(16114,.node [])]),(15821,.node [(16054,.node [])]),(15829,.node []),(15833,.node [(16054,.node [])]),(15857,.node []),(15858,.node []),(16054,.node []),(16089,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_2067 : Common74.tested7 word24_2067 [8044, 9950, 3517, 11499, 15131, 15239, 1911, 4351] 66 tree24_2067 = true := by decide +kernel

def word24_2068 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 176, 194, 196, 75]
def tree24_2068 : Cert := .node [(12274,.node []),(14266,.node []),(14321,.node []),(14322,.node []),(15858,.node []),(16054,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_2068 : Common74.tested7 word24_2068 [8044, 5854, 11709, 7403, 15131, 15239, 1911, 8447] 65 tree24_2068 = true := by decide +kernel

def word24_2069 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 176, 194, 196, 78]
def tree24_2069 : Cert := .node []
theorem cert24_2069 : Common74.tested7 word24_2069 [16236, 5854, 3517, 7403, 15131, 15239, 1911, 8447] 65 tree24_2069 = true := by decide +kernel

def word24_2070 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 176, 194, 196, 79]
def tree24_2070 : Cert := .node [(12249,.node [(15858,.node []),(16054,.node [])]),(12273,.node []),(12274,.node [(15829,.node [])]),(14266,.node [(15829,.node []),(16113,.node [])]),(14321,.node [(16054,.node [])]),(14322,.node []),(15829,.node []),(15857,.node []),(15858,.node []),(16054,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_2070 : Common74.tested7 word24_2070 [8044, 5854, 3517, 7403, 15131, 15239, 1911, 8447] 66 tree24_2070 = true := by decide +kernel

def word24_2071 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 196, 30, 225]
def tree24_2071 : Cert := .node [(14202,.node [(16085,.node [])]),(14266,.node [(16085,.node [])]),(14321,.node []),(14322,.node [(16085,.node [])]),(14328,.node [(16085,.node [])]),(15225,.node [(15798,.node [])]),(15321,.node [(15798,.node [])]),(15345,.node [(15798,.node [])]),(15346,.node []),(15352,.node [(15798,.node [])]),(15798,.node []),(15829,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(16054,.node []),(16085,.node []),(16113,.node []),(16114,.node []),(16120,.node [])]
theorem cert24_2071 : Common74.tested7 word24_2071 [8044, 10974, 9661, 11499, 12059, 8071, 4983, 4351] 66 tree24_2071 = true := by decide +kernel

def word24_2072 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 196, 46, 209]
def tree24_2072 : Cert := .node [(14142,.node []),(14173,.node []),(14201,.node []),(14202,.node []),(14254,.node []),(14262,.node [(15737,.node []),(15965,.node []),(15993,.node [])]),(14266,.node []),(14322,.node [(15709,.node []),(15965,.node [])]),(14328,.node []),(15166,.node []),(15197,.node []),(15225,.node []),(15226,.node []),(15309,.node []),(15317,.node [(15678,.node []),(15738,.node []),(15994,.node [])]),(15321,.node []),(15345,.node [(15678,.node []),(15934,.node [])]),(15352,.node []),(15678,.node []),(15709,.node []),(15737,.node []),(15738,.node []),(15864,.node []),(15934,.node []),(15965,.node []),(15993,.node []),(15994,.node []),(16120,.node [])]
theorem cert24_2072 : Common74.tested7 word24_2072 [8044, 10974, 9661, 11499, 7963, 12167, 4983, 4351] 66 tree24_2072 = true := by decide +kernel

def word24_2073 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 196, 75, 180]
def tree24_2073 : Cert := .node [(14142,.node [(16113,.node [])]),(14202,.node []),(14254,.node [(16113,.node [])]),(14262,.node []),(14266,.node []),(14322,.node []),(14328,.node []),(15166,.node [(16113,.node [])]),(15278,.node [(16113,.node [])]),(15286,.node []),(15290,.node []),(15345,.node [(15678,.node []),(15790,.node []),(15934,.node []),(16046,.node [])]),(15346,.node []),(15678,.node []),(15790,.node []),(15798,.node []),(15802,.node []),(15846,.node []),(15858,.node []),(15860,.node []),(15934,.node []),(16046,.node []),(16054,.node []),(16058,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_2073 : Common74.tested7 word24_2073 [12140, 10974, 5565, 11499, 7963, 8071, 9079, 4351] 66 tree24_2073 = true := by decide +kernel

def word24_2074 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 196, 78, 177]
def tree24_2074 : Cert := .node []
theorem cert24_2074 : Common74.tested7 word24_2074 [8044, 10974, 9661, 11499, 7963, 8071, 9079, 4351] 66 tree24_2074 = true := by decide +kernel

def word24_2075 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 196, 90, 165]
def tree24_2075 : Cert := .node [(14201,.node [(16102,.node [])]),(14297,.node [(15334,.node []),(16102,.node [])]),(14321,.node [(16102,.node [])]),(14328,.node [(16102,.node [])]),(15197,.node [(15858,.node [])]),(15225,.node [(15858,.node []),(16102,.node [])]),(15321,.node []),(15334,.node [(15737,.node []),(15993,.node [])]),(15345,.node []),(15348,.node [(15737,.node [])]),(15352,.node []),(15737,.node []),(15833,.node []),(15857,.node []),(15858,.node [(15965,.node [])]),(15864,.node []),(15965,.node []),(15993,.node []),(16089,.node []),(16102,.node []),(16113,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2075 : Common74.tested7 word24_2075 [8044, 10974, 5565, 11499, 12059, 8071, 9079, 4351] 66 tree24_2075 = true := by decide +kernel

def word24_2076 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 208, 46, 197]
def tree24_2076 : Cert := .node [(8178,.node [(15965,.node [])]),(14142,.node []),(14173,.node []),(14201,.node []),(14202,.node []),(14254,.node []),(14262,.node [(15965,.node [])]),(14266,.node []),(14285,.node []),(14293,.node []),(14297,.node []),(14321,.node []),(14322,.node [(15965,.node [])]),(14328,.node []),(15166,.node []),(15197,.node []),(15225,.node []),(15226,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15345,.node []),(15352,.node []),(15965,.node [(16242,.node []),(16368,.node [])]),(16217,.node []),(16218,.node []),(16241,.node []),(16242,.node []),(16344,.node []),(16368,.node [])]
theorem cert24_2076 : Common74.tested7 word24_2076 [8044, 10974, 3517, 11499, 14107, 12167, 4983, 4351] 66 tree24_2076 = true := by decide +kernel

def word24_2077 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 208, 77, 166]
def tree24_2077 : Cert := .node [(16370,.node []),(8178,.node [(15197,.node []),(15965,.node [])]),(12274,.node []),(14173,.node [(15858,.node []),(16114,.node [])]),(14189,.node []),(14190,.node []),(14201,.node []),(14204,.node []),(14285,.node [(15858,.node []),(16114,.node [])]),(14293,.node []),(14297,.node []),(14309,.node []),(14316,.node []),(14321,.node []),(14322,.node [(15965,.node [])]),(14324,.node []),(14328,.node []),(15197,.node [(15858,.node []),(16114,.node [])]),(15213,.node []),(15214,.node []),(15225,.node []),(15228,.node []),(15309,.node [(15858,.node [])]),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node []),(15345,.node [(15951,.node [])]),(15346,.node [(15965,.node [])]),(15348,.node []),(15352,.node []),(15858,.node []),(15951,.node []),(15965,.node [(16306,.node [])]),(16114,.node []),(16116,.node []),(16217,.node []),(16241,.node []),(16242,.node []),(16306,.node []),(16338,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_2077 : Common74.tested7 word24_2077 [12140, 6878, 3517, 11499, 14107, 8071, 9079, 4351] 66 tree24_2077 = true := by decide +kernel

def word24_2078 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 194, 208, 78, 165]
def tree24_2078 : Cert := .node [(15197,.node [(15858,.node [])]),(15213,.node [(15858,.node [])]),(15214,.node []),(15225,.node [(15858,.node []),(16102,.node [])]),(15228,.node [(15858,.node [])]),(15278,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15333,.node [(15707,.node [])]),(15334,.node []),(15340,.node []),(15345,.node [(15951,.node [])]),(15348,.node [(15707,.node [])]),(15352,.node []),(15707,.node [(16116,.node [])]),(15858,.node [(15965,.node [])]),(15951,.node []),(15965,.node []),(16102,.node []),(16116,.node [])]
theorem cert24_2078 : Common74.tested7 word24_2078 [8044, 10974, 3517, 11499, 14107, 8071, 9079, 4351] 66 tree24_2078 = true := by decide +kernel

def word24_2079 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 162, 196, 78, 204]
def tree24_2079 : Cert := .node [(8058,.node [(16085,.node [])]),(8184,.node []),(12154,.node [(16085,.node [])]),(12280,.node []),(14202,.node [(16085,.node [])]),(14266,.node [(16085,.node [])]),(14322,.node [(15903,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(14328,.node [(16085,.node [])]),(15903,.node []),(15934,.node []),(15951,.node []),(15963,.node []),(15965,.node []),(15982,.node []),(15994,.node []),(15996,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16108,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2079 : Common74.tested7 word24_2079 [15724, 10974, 1981, 3819, 15643, 15239, 1911, 4351] 66 tree24_2079 = true := by decide +kernel

def word24_2080 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 162, 196, 200, 78]
def tree24_2080 : Cert := .node [(12154,.node []),(12280,.node []),(14322,.node [(15903,.node [(11244,.node [])]),(15965,.node [(11719,.node [])])]),(15903,.node []),(15934,.node []),(15951,.node []),(15963,.node []),(15965,.node []),(15982,.node []),(15994,.node []),(15996,.node []),(16089,.node []),(16120,.node [])]
theorem cert24_2080 : Common74.tested7 word24_2080 [15724, 6878, 6077, 3819, 15643, 15239, 1911, 8447] 65 tree24_2080 = true := by decide +kernel

def word24_2081 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 164, 194, 78, 204]
def tree24_2081 : Cert := .node [(7995,.node [(16116,.node [])]),(7998,.node []),(8057,.node [(16054,.node [])]),(8060,.node []),(8110,.node [(14321,.node [])]),(8118,.node [(14297,.node []),(15981,.node []),(15993,.node [])]),(8122,.node []),(8172,.node [(14259,.node [])]),(8180,.node [(14235,.node []),(15919,.node []),(15931,.node [])]),(8184,.node []),(12091,.node [(16116,.node [])]),(12094,.node []),(12153,.node [(16054,.node [])]),(12156,.node []),(12206,.node [(14321,.node [])]),(12214,.node [(14297,.node []),(15981,.node []),(15993,.node [])]),(12218,.node []),(12268,.node [(14259,.node [])]),(12276,.node [(14235,.node []),(15919,.node []),(15931,.node [])]),(12280,.node []),(14139,.node [(16116,.node [])]),(14142,.node []),(14201,.node [(16054,.node [])]),(14204,.node []),(14235,.node [(16116,.node [])]),(14254,.node []),(14259,.node [(15965,.node []),(15996,.node []),(16108,.node []),(16116,.node []),(16120,.node [])]),(14262,.node [(15981,.node []),(15993,.node []),(16120,.node [])]),(14266,.node [(16116,.node [])]),(14297,.node [(16054,.node [])]),(14316,.node []),(14321,.node [(15903,.node []),(15934,.node []),(16046,.node []),(16054,.node []),(16058,.node [])]),(14324,.node [(15919,.node []),(15931,.node []),(16058,.node [])]),(14328,.node [(16054,.node [])]),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16046,.node []),(16054,.node []),(16058,.node []),(16108,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2081 : Common74.tested7 word24_2081 [15724, 9950, 3005, 3819, 15643, 15239, 1911, 4351] 66 tree24_2081 = true := by decide +kernel

def word24_2082 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 164, 200, 78, 198]
def tree24_2082 : Cert := .node [(7995,.node []),(7998,.node [(16113,.node [])]),(8057,.node []),(8060,.node [(16051,.node [])]),(8091,.node [(14324,.node [])]),(8115,.node [(14316,.node []),(15965,.node []),(15996,.node [])]),(8122,.node []),(8153,.node [(14262,.node [])]),(8177,.node [(14254,.node []),(15903,.node []),(15934,.node [])]),(8184,.node []),(12091,.node []),(12094,.node [(16113,.node [])]),(12153,.node []),(12156,.node [(16051,.node [])]),(12187,.node [(14324,.node [])]),(12211,.node [(14316,.node []),(15965,.node []),(15996,.node [])]),(12218,.node []),(12249,.node [(14262,.node [])]),(12273,.node [(14254,.node []),(15903,.node []),(15934,.node [])]),(12280,.node []),(14139,.node []),(14142,.node [(16113,.node [])]),(14201,.node []),(14204,.node [(16051,.node [])]),(14235,.node []),(14254,.node [(16113,.node [])]),(14259,.node [(15965,.node []),(15996,.node []),(16120,.node [])]),(14262,.node [(15981,.node []),(15993,.node []),(16089,.node []),(16113,.node []),(16120,.node [])]),(14266,.node [(16113,.node [])]),(14297,.node []),(14316,.node [(16051,.node [])]),(14321,.node [(15903,.node []),(15934,.node []),(16058,.node [])]),(14324,.node [(15919,.node []),(15931,.node []),(16027,.node []),(16051,.node []),(16058,.node [])]),(14328,.node [(16051,.node [])]),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16027,.node []),(16051,.node []),(16058,.node []),(16089,.node []),(16113,.node []),(16120,.node [])]
theorem cert24_2082 : Common74.tested7 word24_2082 [15724, 3806, 3005, 9963, 15643, 15239, 1911, 4351] 66 tree24_2082 = true := by decide +kernel

def word24_2083 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 168, 196, 78, 198]
def tree24_2083 : Cert := .node [(8058,.node [(16101,.node [])]),(8184,.node []),(12154,.node []),(12280,.node []),(14202,.node [(16101,.node [])]),(14266,.node [(16101,.node [])]),(14322,.node [(15981,.node []),(16077,.node []),(16101,.node []),(16108,.node [])]),(14328,.node [(16101,.node [])]),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(16077,.node []),(16089,.node []),(16101,.node []),(16108,.node []),(16113,.node []),(16120,.node [])]
theorem cert24_2083 : Common74.tested7 word24_2083 [15724, 3806, 1981, 10987, 15643, 15239, 1911, 4351] 66 tree24_2083 = true := by decide +kernel

def word24_2084 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 196, 200, 46, 198]
def tree24_2084 : Cert := .node [(7998,.node [(16113,.node [])]),(8057,.node []),(8058,.node []),(8153,.node []),(8177,.node [(15934,.node [])]),(8184,.node []),(14142,.node [(16113,.node [])]),(14201,.node []),(14202,.node []),(14297,.node [(15346,.node [])]),(14321,.node [(15934,.node [])]),(14328,.node []),(15166,.node [(16113,.node [])]),(15225,.node []),(15226,.node []),(15290,.node []),(15321,.node []),(15345,.node [(15934,.node [])]),(15346,.node [(15965,.node [])]),(15352,.node []),(15934,.node []),(15965,.node []),(15993,.node []),(15994,.node []),(16089,.node []),(16113,.node []),(16120,.node [])]
theorem cert24_2084 : Common74.tested7 word24_2084 [15724, 3806, 3005, 9963, 15643, 12167, 4983, 4351] 66 tree24_2084 = true := by decide +kernel

def word24_2085 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 196, 200, 78, 166]
def tree24_2085 : Cert := .node [(12091,.node []),(12094,.node [(16113,.node [])]),(12123,.node [(14324,.node [])]),(12142,.node []),(12153,.node []),(12154,.node []),(12156,.node [(15315,.node [])]),(12249,.node []),(12273,.node [(15903,.node []),(15934,.node [])]),(12280,.node []),(14139,.node []),(14142,.node [(16113,.node [])]),(14171,.node []),(14190,.node []),(14201,.node []),(14202,.node []),(14204,.node [(15315,.node [])]),(14297,.node [(15346,.node [])]),(14316,.node [(15283,.node []),(15315,.node [])]),(14321,.node [(15903,.node []),(15934,.node [])]),(14324,.node [(15195,.node []),(15259,.node []),(15315,.node []),(15321,.node []),(15903,.node []),(15919,.node []),(15931,.node []),(15951,.node []),(15963,.node [])]),(14328,.node [(15315,.node [])]),(15163,.node []),(15166,.node [(16113,.node [])]),(15195,.node []),(15214,.node []),(15225,.node []),(15226,.node []),(15228,.node []),(15259,.node []),(15283,.node [(15965,.node []),(15996,.node [])]),(15290,.node []),(15315,.node [(15934,.node []),(15996,.node [])]),(15321,.node []),(15345,.node [(15903,.node []),(15934,.node [])]),(15346,.node [(15903,.node []),(15965,.node [])]),(15352,.node []),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15951,.node []),(15963,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16089,.node []),(16113,.node []),(16120,.node [])]
theorem cert24_2085 : Common74.tested7 word24_2085 [15724, 3806, 3005, 9963, 15643, 8071, 9079, 4351] 66 tree24_2085 = true := by decide +kernel

def word24_2086 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 145, 196, 200, 102, 142]
def tree24_2086 : Cert := .node [(7998,.node [(16113,.node [])]),(8153,.node []),(8177,.node [(15934,.node []),(15965,.node [])]),(14142,.node [(16113,.node [])]),(14297,.node [(15346,.node [])]),(14321,.node [(15934,.node []),(15965,.node [])]),(14324,.node [(15321,.node [])]),(15166,.node [(16113,.node [])]),(15290,.node []),(15321,.node []),(15345,.node [(15934,.node []),(15965,.node [])]),(15346,.node [(15934,.node []),(15965,.node [])]),(15934,.node []),(15965,.node []),(16089,.node []),(16113,.node [])]
theorem cert24_2086 : Common74.tested7 word24_2086 [15724, 3806, 3005, 5867, 15643, 12167, 9079, 4351] 66 tree24_2086 = true := by decide +kernel

def word24_2087 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 161, 200, 78, 198]
def tree24_2087 : Cert := .node [(7983,.node [(14328,.node [])]),(8045,.node [(14266,.node [])]),(8079,.node [(16113,.node [])]),(8103,.node [(14328,.node [])]),(8110,.node [(16113,.node [])]),(8118,.node []),(8141,.node [(16051,.node [])]),(8165,.node [(14266,.node [])]),(8172,.node [(16051,.node [])]),(8180,.node []),(12079,.node []),(12141,.node []),(12175,.node []),(12199,.node [(14328,.node [])]),(12206,.node [(16113,.node [])]),(12214,.node []),(12237,.node []),(12261,.node [(14266,.node [])]),(12268,.node [(16051,.node [])]),(12276,.node []),(14127,.node []),(14142,.node [(16113,.node [])]),(14189,.node []),(14204,.node [(16051,.node [])]),(14223,.node []),(14247,.node []),(14254,.node [(16113,.node [])]),(14262,.node [(16113,.node [])]),(14266,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node [])]),(14285,.node []),(14309,.node []),(14316,.node [(16051,.node [])]),(14324,.node [(16051,.node [])]),(14328,.node [(16023,.node []),(16039,.node []),(16051,.node []),(16054,.node [])]),(15919,.node []),(15981,.node []),(16015,.node []),(16023,.node []),(16039,.node []),(16046,.node []),(16051,.node []),(16054,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16108,.node []),(16113,.node []),(16116,.node [])]
theorem cert24_2087 : Common74.tested7 word24_2087 [15212, 3806, 3517, 9963, 15643, 15239, 1911, 4351] 66 tree24_2087 = true := by decide +kernel

def word24_2088 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 196, 75, 204]
def tree24_2088 : Cert := .node [(14159,.node []),(14266,.node []),(15345,.node []),(15695,.node []),(15738,.node []),(15802,.node []),(15858,.node []),(15864,.node []),(16171,.node []),(16186,.node []),(16312,.node [])]
theorem cert24_2088 : Common74.tested7 word24_2088 [12140, 10974, 5565, 3819, 15643, 15239, 1911, 4351] 66 tree24_2088 = true := by decide +kernel

def word24_2089 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 196, 78, 201]
def tree24_2089 : Cert := .node [(14159,.node []),(14223,.node []),(14266,.node [(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(16085,.node []),(16325,.node [])]),(14279,.node [(15864,.node []),(16312,.node [])]),(14285,.node [(15858,.node []),(15934,.node [])]),(15135,.node []),(15151,.node []),(15163,.node []),(15166,.node []),(15317,.node []),(15333,.node []),(15345,.node [(15934,.node [])]),(15348,.node [(15931,.node [])]),(15695,.node []),(15738,.node [(16085,.node [])]),(15759,.node []),(15802,.node [(16085,.node [])]),(15815,.node []),(15821,.node []),(15858,.node [(16085,.node [])]),(15864,.node [(16085,.node [])]),(15903,.node []),(15919,.node []),(15931,.node [(16340,.node [])]),(15934,.node []),(16085,.node [(16186,.node [])]),(16143,.node []),(16158,.node []),(16171,.node []),(16186,.node []),(16199,.node []),(16269,.node []),(16312,.node []),(16325,.node []),(16340,.node [])]
theorem cert24_2089 : Common74.tested7 word24_2089 [8044, 10974, 9661, 3819, 15643, 15239, 1911, 4351] 66 tree24_2089 = true := by decide +kernel

def word24_2090 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 196, 200, 75]
def tree24_2090 : Cert := .node [(15858,.node [])]
theorem cert24_2090 : Common74.tested7 word24_2090 [8044, 6878, 13757, 3819, 15643, 15239, 1911, 8447] 65 tree24_2090 = true := by decide +kernel

def word24_2091 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 196, 200, 78]
def tree24_2091 : Cert := .node [(14279,.node []),(15931,.node [])]
theorem cert24_2091 : Common74.tested7 word24_2091 [16236, 6878, 5565, 3819, 15643, 15239, 1911, 8447] 65 tree24_2091 = true := by decide +kernel

def word24_2092 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 196, 200, 79]
def tree24_2092 : Cert := .node [(14279,.node []),(15163,.node []),(15345,.node []),(15815,.node []),(15858,.node []),(15931,.node [])]
theorem cert24_2092 : Common74.tested7 word24_2092 [8044, 6878, 5565, 3819, 15643, 15239, 1911, 8447] 66 tree24_2092 = true := by decide +kernel

def word24_2093 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 200, 77, 198]
def tree24_2093 : Cert := .node [(12231,.node []),(14159,.node []),(14285,.node [(15346,.node []),(15858,.node []),(16306,.node [])]),(15151,.node []),(15183,.node []),(15197,.node []),(15213,.node []),(15214,.node []),(15225,.node []),(15228,.node [(16051,.node []),(16083,.node [])]),(15283,.node []),(15309,.node []),(15315,.node []),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node []),(15345,.node []),(15346,.node [(15965,.node [])]),(15348,.node []),(15352,.node []),(15858,.node [(15965,.node []),(16077,.node [])]),(15919,.node []),(15951,.node []),(15965,.node [(16306,.node [])]),(16051,.node []),(16077,.node []),(16083,.node []),(16085,.node []),(16089,.node []),(16199,.node []),(16291,.node []),(16306,.node []),(16323,.node []),(16325,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_2093 : Common74.tested7 word24_2093 [12140, 6878, 3517, 9963, 15643, 15239, 1911, 4351] 66 tree24_2093 = true := by decide +kernel

def word24_2094 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 162, 200, 78, 197]
def tree24_2094 : Cert := .node [(8135,.node []),(14159,.node []),(14285,.node [(15858,.node []),(15934,.node [])]),(15135,.node []),(15151,.node []),(15163,.node []),(15166,.node []),(15183,.node []),(15195,.node []),(15197,.node []),(15213,.node []),(15214,.node []),(15225,.node []),(15226,.node [(16085,.node [])]),(15228,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node [(15931,.node [])]),(15345,.node [(15934,.node [])]),(15348,.node [(15931,.node []),(15963,.node [])]),(15352,.node [(15919,.node [])]),(15815,.node []),(15858,.node [(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(15903,.node []),(15919,.node []),(15931,.node [(16340,.node [])]),(15934,.node []),(15951,.node []),(15963,.node [(16340,.node [])]),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16199,.node []),(16325,.node []),(16340,.node [])]
theorem cert24_2094 : Common74.tested7 word24_2094 [8044, 10974, 3517, 9963, 15643, 15239, 1911, 4351] 66 tree24_2094 = true := by decide +kernel

def word24_2095 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 148, 168, 194, 77, 198]
def tree24_2095 : Cert := .node [(16370,.node []),(8178,.node [(15197,.node []),(15309,.node [])]),(12274,.node []),(14322,.node [(15197,.node []),(15309,.node [])]),(14328,.node []),(15197,.node []),(15213,.node []),(15214,.node []),(15225,.node []),(15228,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15858,.node []),(15993,.node []),(16089,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16242,.node []),(16306,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_2095 : Common74.tested7 word24_2095 [12140, 5854, 3517, 10987, 15643, 15239, 1911, 4351] 66 tree24_2095 = true := by decide +kernel

def part24_089 : List (List Nat) := [word24_2066,word24_2067,word24_2068,word24_2069,word24_2070,word24_2071,word24_2072,word24_2073,word24_2074,word24_2075,word24_2076,word24_2077,word24_2078,word24_2079,word24_2080,word24_2081,word24_2082,word24_2083,word24_2084,word24_2085,word24_2086,word24_2087,word24_2088,word24_2089,word24_2090,word24_2091,word24_2092,word24_2093,word24_2094,word24_2095]
theorem done24_089 (U : List Nat) (h : U ∈ part24_089) : fastFinish U = false := by
  simp only [part24_089,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_2066
  · exact Common74.sound _ _ _ _ cert24_2067
  · exact Common74.sound _ _ _ _ cert24_2068
  · exact Common74.sound _ _ _ _ cert24_2069
  · exact Common74.sound _ _ _ _ cert24_2070
  · exact Common74.sound _ _ _ _ cert24_2071
  · exact Common74.sound _ _ _ _ cert24_2072
  · exact Common74.sound _ _ _ _ cert24_2073
  · exact Common74.sound _ _ _ _ cert24_2074
  · exact Common74.sound _ _ _ _ cert24_2075
  · exact Common74.sound _ _ _ _ cert24_2076
  · exact Common74.sound _ _ _ _ cert24_2077
  · exact Common74.sound _ _ _ _ cert24_2078
  · exact Common74.sound _ _ _ _ cert24_2079
  · exact Common74.sound _ _ _ _ cert24_2080
  · exact Common74.sound _ _ _ _ cert24_2081
  · exact Common74.sound _ _ _ _ cert24_2082
  · exact Common74.sound _ _ _ _ cert24_2083
  · exact Common74.sound _ _ _ _ cert24_2084
  · exact Common74.sound _ _ _ _ cert24_2085
  · exact Common74.sound _ _ _ _ cert24_2086
  · exact Common74.sound _ _ _ _ cert24_2087
  · exact Common74.sound _ _ _ _ cert24_2088
  · exact Common74.sound _ _ _ _ cert24_2089
  · exact Common74.sound _ _ _ _ cert24_2090
  · exact Common74.sound _ _ _ _ cert24_2091
  · exact Common74.sound _ _ _ _ cert24_2092
  · exact Common74.sound _ _ _ _ cert24_2093
  · exact Common74.sound _ _ _ _ cert24_2094
  · exact Common74.sound _ _ _ _ cert24_2095
end Phase75
#print axioms Phase75.done24_089
