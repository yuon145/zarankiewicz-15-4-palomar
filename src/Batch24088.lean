module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_2036 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 102, 204]
def tree24_2036 : Cert := .node [(8122,.node []),(8178,.node []),(8180,.node []),(14266,.node []),(14297,.node [(15798,.node []),(15846,.node []),(15858,.node []),(15860,.node [])]),(14321,.node [(15790,.node [])]),(14322,.node []),(14324,.node []),(15678,.node [(16114,.node [])]),(15790,.node []),(15798,.node [(15965,.node [])]),(15802,.node []),(15846,.node [(15965,.node [])]),(15858,.node [(15965,.node [])]),(15860,.node []),(15965,.node []),(16058,.node []),(16114,.node []),(16116,.node [])]
theorem cert24_2036 : Common74.tested7 word24_2036 [15212, 9950, 3517, 7403, 15131, 12167, 1911, 4351] 66 tree24_2036 = true := by decide +kernel

def word24_2037 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 108, 198]
def tree24_2037 : Cert := .node [(8057,.node [(15846,.node [])]),(8178,.node []),(8180,.node []),(8184,.node []),(14201,.node [(15846,.node [])]),(14297,.node [(15798,.node []),(15846,.node [])]),(14321,.node [(15790,.node []),(15846,.node [])]),(14322,.node []),(14324,.node []),(14328,.node [(15846,.node [])]),(15737,.node []),(15790,.node []),(15798,.node [(15993,.node [])]),(15846,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16114,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2037 : Common74.tested7 word24_2037 [15212, 5854, 3517, 11499, 15131, 12167, 1911, 4351] 66 tree24_2037 = true := by decide +kernel

def word24_2038 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 196, 46]
def tree24_2038 : Cert := .node [(12153,.node []),(12154,.node []),(12218,.node []),(12274,.node []),(12280,.node []),(14201,.node []),(14202,.node []),(14297,.node []),(14321,.node []),(14328,.node []),(15678,.node []),(15737,.node []),(15738,.node []),(15864,.node []),(15965,.node []),(15993,.node []),(15994,.node []),(16120,.node [])]
theorem cert24_2038 : Common74.tested7 word24_2038 [15212, 5854, 3517, 7403, 15131, 8071, 10103, 8447] 65 tree24_2038 = true := by decide +kernel

def word24_2039 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 196, 78]
def tree24_2039 : Cert := .node []
theorem cert24_2039 : Common74.tested7 word24_2039 [15212, 5854, 3517, 7403, 15131, 16263, 1911, 8447] 65 tree24_2039 = true := by decide +kernel

def word24_2040 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 196, 102]
def tree24_2040 : Cert := .node [(12218,.node []),(12274,.node []),(12276,.node []),(14297,.node []),(14321,.node []),(14324,.node []),(15860,.node []),(16116,.node [])]
theorem cert24_2040 : Common74.tested7 word24_2040 [15212, 5854, 3517, 15595, 15131, 8071, 1911, 8447] 65 tree24_2040 = true := by decide +kernel

def word24_2041 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 196, 106]
def tree24_2041 : Cert := .node [(12274,.node []),(12276,.node []),(14202,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15860,.node []),(15994,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2041 : Common74.tested7 word24_2041 [15212, 5854, 11709, 7403, 15131, 8071, 1911, 8447] 65 tree24_2041 = true := by decide +kernel

def word24_2042 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 194, 196, 110]
def tree24_2042 : Cert := .node [(12153,.node []),(12154,.node []),(12156,.node []),(12218,.node []),(12268,.node []),(12274,.node [(15981,.node [])]),(12276,.node []),(12280,.node []),(14201,.node []),(14202,.node []),(14204,.node []),(14297,.node []),(14316,.node []),(14321,.node [(15726,.node [])]),(14324,.node []),(14328,.node []),(15678,.node []),(15726,.node []),(15737,.node []),(15738,.node []),(15740,.node []),(15852,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16108,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2042 : Common74.tested7 word24_2042 [15212, 5854, 3517, 7403, 15131, 8071, 1911, 8447] 66 tree24_2042 = true := by decide +kernel

def word24_2043 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 200, 102, 198]
def tree24_2043 : Cert := .node [(8122,.node []),(8153,.node []),(8177,.node []),(8178,.node []),(14266,.node [(16113,.node [])]),(14297,.node [(15858,.node [])]),(14321,.node [(16058,.node [])]),(14322,.node [(15833,.node [])]),(14324,.node [(15827,.node []),(15833,.node []),(16051,.node []),(16058,.node [])]),(15678,.node [(16051,.node []),(16083,.node []),(16113,.node []),(16114,.node [])]),(15795,.node [(15965,.node [])]),(15802,.node []),(15827,.node [(15965,.node [])]),(15833,.node []),(15857,.node [(15965,.node [])]),(15858,.node [(15965,.node [])]),(15965,.node []),(16051,.node []),(16058,.node []),(16083,.node []),(16089,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_2043 : Common74.tested7 word24_2043 [15212, 3806, 3517, 13547, 15131, 12167, 1911, 4351] 66 tree24_2043 = true := by decide +kernel

def word24_2044 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 145, 224, 78, 198]
def tree24_2044 : Cert := .node [(8057,.node [(15846,.node [])]),(8058,.node [(16101,.node [])]),(8060,.node [(15827,.node []),(16051,.node [])]),(8177,.node [(15726,.node [])]),(8178,.node [(15981,.node [])]),(8180,.node [(15707,.node []),(15931,.node [])]),(12153,.node []),(12154,.node []),(12156,.node [(15827,.node []),(16051,.node [])]),(12273,.node []),(12274,.node []),(12276,.node [(15707,.node []),(15931,.node [])]),(15675,.node [(16085,.node []),(16114,.node []),(16116,.node [])]),(15678,.node [(16051,.node []),(16083,.node []),(16101,.node []),(16113,.node []),(16114,.node [])]),(15707,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node [])]),(15726,.node [(16051,.node []),(16085,.node [])]),(15737,.node [(16083,.node []),(16085,.node [])]),(15738,.node [(16051,.node []),(16085,.node [])]),(15740,.node [(16051,.node []),(16083,.node [])]),(15795,.node [(15965,.node []),(15994,.node []),(15996,.node [])]),(15798,.node [(15931,.node []),(15963,.node []),(15981,.node []),(15993,.node []),(15994,.node [])]),(15827,.node [(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node [])]),(15846,.node [(15931,.node []),(15965,.node [])]),(15857,.node [(15963,.node []),(15965,.node [])]),(15858,.node [(15931,.node []),(15965,.node [])]),(15860,.node [(15931,.node []),(15963,.node [])]),(15931,.node []),(15963,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16051,.node []),(16083,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16114,.node []),(16116,.node [])]
theorem cert24_2044 : Common74.tested7 word24_2044 [15212, 3806, 3517, 11499, 15131, 14215, 1911, 4351] 66 tree24_2044 = true := by decide +kernel

def word24_2045 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 161, 194, 78, 212]
def tree24_2045 : Cert := .node [(12142,.node []),(12156,.node []),(12206,.node []),(12261,.node []),(12262,.node []),(12268,.node []),(12276,.node []),(12280,.node []),(14189,.node [(15802,.node []),(15858,.node [])]),(14190,.node [(16113,.node [])]),(14204,.node []),(14254,.node [(16113,.node [])]),(14285,.node []),(14309,.node [(15738,.node []),(15802,.node [])]),(14310,.node []),(14316,.node []),(14324,.node []),(14328,.node [(15783,.node []),(16039,.node [])]),(15678,.node [(16113,.node [])]),(15726,.node []),(15738,.node [(16039,.node []),(16085,.node [])]),(15740,.node []),(15783,.node []),(15790,.node []),(15798,.node []),(15802,.node [(16085,.node [])]),(15815,.node []),(15845,.node []),(15846,.node []),(15852,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15982,.node []),(15996,.node []),(16039,.node []),(16046,.node []),(16071,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16108,.node []),(16113,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2045 : Common74.tested7 word24_2045 [15212, 9950, 3517, 11499, 7963, 15239, 1911, 4351] 66 tree24_2045 = true := by decide +kernel

def word24_2046 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 161, 194, 86, 204]
def tree24_2046 : Cert := .node [(8110,.node []),(8165,.node []),(8166,.node []),(8180,.node []),(14254,.node [(16113,.node [])]),(14285,.node [(15802,.node []),(15858,.node [])]),(14309,.node [(15802,.node [])]),(14310,.node []),(14324,.node []),(15678,.node [(16113,.node [])]),(15790,.node []),(15798,.node []),(15802,.node [(16085,.node [])]),(15845,.node []),(15846,.node []),(15858,.node [(16085,.node [])]),(15860,.node []),(16046,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16116,.node [])]
theorem cert24_2046 : Common74.tested7 word24_2046 [15212, 9950, 3517, 7403, 12059, 15239, 1911, 4351] 66 tree24_2046 = true := by decide +kernel

def word24_2047 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 161, 194, 92, 198]
def tree24_2047 : Cert := .node [(8165,.node [(15738,.node [])]),(8180,.node []),(8184,.node []),(14309,.node [(15738,.node []),(15802,.node []),(15858,.node []),(15864,.node []),(16120,.node [])]),(14324,.node []),(14328,.node [(15845,.node []),(16101,.node [])]),(15678,.node [(16113,.node [])]),(15738,.node [(16085,.node [])]),(15802,.node [(16085,.node [])]),(15845,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2047 : Common74.tested7 word24_2047 [15212, 5854, 3517, 11499, 12059, 15239, 1911, 4351] 66 tree24_2047 = true := by decide +kernel

def word24_2048 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 161, 194, 208, 78]
def tree24_2048 : Cert := .node [(14189,.node [(15858,.node [])]),(14190,.node []),(14204,.node []),(14309,.node []),(14310,.node []),(14324,.node []),(15858,.node []),(16102,.node []),(16116,.node [])]
theorem cert24_2048 : Common74.tested7 word24_2048 [15212, 5854, 7613, 7403, 12059, 15239, 1911, 8447] 65 tree24_2048 = true := by decide +kernel

def word24_2049 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 161, 200, 86, 198]
def tree24_2049 : Cert := .node [(8110,.node [(16113,.node [])]),(8141,.node [(15858,.node [])]),(8165,.node []),(8166,.node []),(8180,.node []),(14254,.node [(16113,.node [])]),(14285,.node [(15858,.node [])]),(14309,.node []),(14310,.node []),(14324,.node []),(15663,.node [(16113,.node [])]),(15695,.node [(16113,.node [])]),(15790,.node [(16113,.node [])]),(15798,.node []),(15821,.node []),(15845,.node []),(15846,.node []),(15858,.node [(15919,.node []),(15951,.node []),(16077,.node [])]),(15860,.node []),(15919,.node []),(15951,.node []),(16046,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16116,.node [])]
theorem cert24_2049 : Common74.tested7 word24_2049 [15212, 3806, 3517, 13547, 12059, 15239, 1911, 4351] 66 tree24_2049 = true := by decide +kernel

def word24_2050 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 161, 208, 78, 198]
def tree24_2050 : Cert := .node [(8045,.node [(15858,.node [])]),(8046,.node [(16113,.node [])]),(8060,.node []),(8165,.node [(15738,.node [])]),(8166,.node [(15993,.node [])]),(8180,.node []),(12141,.node []),(12142,.node []),(12156,.node []),(12261,.node []),(12262,.node []),(12276,.node []),(15663,.node []),(15678,.node [(16113,.node [])]),(15695,.node [(16113,.node [])]),(15725,.node []),(15726,.node []),(15738,.node [(16039,.node []),(16085,.node [])]),(15740,.node []),(15783,.node []),(15798,.node [(15993,.node [])]),(15815,.node [(15993,.node [])]),(15845,.node []),(15846,.node []),(15858,.node [(15919,.node []),(15965,.node [])]),(15860,.node []),(15919,.node []),(15951,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16039,.node []),(16071,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16116,.node [])]
theorem cert24_2050 : Common74.tested7 word24_2050 [15212, 3806, 3517, 11499, 14107, 15239, 1911, 4351] 66 tree24_2050 = true := by decide +kernel

def word24_2051 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 75, 212]
def tree24_2051 : Cert := .node [(8058,.node []),(8122,.node []),(8178,.node []),(8184,.node []),(14202,.node []),(14266,.node []),(14322,.node []),(14328,.node []),(15345,.node []),(16113,.node []),(16186,.node []),(16242,.node []),(16312,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2051 : Common74.tested7 word24_2051 [12140, 10974, 5565, 11499, 7963, 15239, 1911, 4351] 66 tree24_2051 = true := by decide +kernel

def word24_2052 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 77, 210]
def tree24_2052 : Cert := .node [(16333,.node []),(8141,.node [(15858,.node [])]),(8184,.node []),(12237,.node []),(12274,.node []),(14285,.node [(15858,.node [])]),(14322,.node [(15197,.node []),(15309,.node []),(15695,.node []),(15821,.node []),(15965,.node []),(16077,.node []),(16269,.node [])]),(15197,.node [(15858,.node [])]),(15213,.node []),(15225,.node []),(15228,.node []),(15309,.node [(15858,.node [])]),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15695,.node []),(15821,.node []),(15858,.node [(16269,.node [])]),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16205,.node []),(16220,.node []),(16269,.node []),(16325,.node []),(16329,.node []),(16332,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2052 : Common74.tested7 word24_2052 [12140, 6878, 9661, 11499, 7963, 15239, 1911, 4351] 66 tree24_2052 = true := by decide +kernel

def word24_2053 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 78, 209]
def tree24_2053 : Cert := .node [(12154,.node [(16085,.node [])]),(12237,.node []),(12280,.node []),(14202,.node [(16085,.node [])]),(14266,.node [(16085,.node [])]),(14285,.node []),(14322,.node [(15695,.node [(16085,.node [])]),(15821,.node []),(15919,.node []),(15951,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(14328,.node [(16085,.node [])]),(15695,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node [])]),(15738,.node [(16085,.node [])]),(15821,.node []),(15864,.node []),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15951,.node []),(15963,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15994,.node []),(15996,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16101,.node []),(16108,.node []),(16113,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_2053 : Common74.tested7 word24_2053 [8044, 10974, 9661, 11499, 7963, 15239, 1911, 4351] 66 tree24_2053 = true := by decide +kernel

def word24_2054 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 86, 201]
def tree24_2054 : Cert := .node [(16333,.node []),(8122,.node [(16085,.node [])]),(8141,.node []),(8178,.node []),(12237,.node [(15858,.node [])]),(12280,.node []),(14266,.node [(15309,.node []),(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16325,.node [])]),(14285,.node [(15858,.node [])]),(14322,.node [(15197,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15695,.node []),(15821,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16269,.node [])]),(15197,.node [(15858,.node [])]),(15309,.node [(15802,.node []),(15858,.node [])]),(15317,.node [(15802,.node []),(15858,.node [])]),(15321,.node [(15858,.node [])]),(15333,.node [(15802,.node [])]),(15345,.node [(15802,.node [])]),(15348,.node [(15802,.node [])]),(15695,.node []),(15802,.node [(16085,.node []),(16325,.node [])]),(15821,.node []),(15858,.node [(16269,.node [])]),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16205,.node []),(16220,.node []),(16269,.node []),(16312,.node []),(16325,.node []),(16329,.node []),(16332,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2054 : Common74.tested7 word24_2054 [8044, 10974, 9661, 7403, 12059, 15239, 1911, 4351] 66 tree24_2054 = true := by decide +kernel

def word24_2055 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 92, 195]
def tree24_2055 : Cert := .node [(16250,.node []),(16314,.node []),(16370,.node []),(16376,.node []),(8058,.node []),(8122,.node []),(8178,.node []),(8184,.node []),(12154,.node []),(12218,.node []),(12274,.node []),(12280,.node []),(14202,.node []),(14266,.node [(15345,.node [])]),(14322,.node []),(14328,.node []),(15225,.node [(15858,.node [])]),(15226,.node []),(15290,.node []),(15321,.node []),(15345,.node [(15738,.node []),(15802,.node [])]),(15346,.node []),(15352,.node []),(15738,.node []),(15802,.node []),(15858,.node []),(15864,.node []),(15994,.node []),(16058,.node []),(16113,.node [(16186,.node [])]),(16114,.node []),(16120,.node []),(16186,.node []),(16218,.node []),(16234,.node []),(16242,.node []),(16248,.node []),(16282,.node []),(16298,.node []),(16306,.node []),(16312,.node []),(16338,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_2055 : Common74.tested7 word24_2055 [8044, 6878, 9661, 11499, 12059, 15239, 1911, 4351] 66 tree24_2055 = true := by decide +kernel

def word24_2056 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 208, 75]
def tree24_2056 : Cert := .node [(12154,.node []),(12218,.node []),(12274,.node []),(12280,.node []),(14322,.node []),(15345,.node []),(16113,.node []),(16242,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2056 : Common74.tested7 word24_2056 [8044, 6878, 13757, 7403, 12059, 15239, 1911, 8447] 65 tree24_2056 = true := by decide +kernel

def word24_2057 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 208, 77]
def tree24_2057 : Cert := .node [(12237,.node []),(12280,.node []),(14285,.node []),(14322,.node []),(15345,.node []),(16113,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2057 : Common74.tested7 word24_2057 [8044, 15070, 5565, 7403, 12059, 15239, 1911, 8447] 65 tree24_2057 = true := by decide +kernel

def word24_2058 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 208, 78]
def tree24_2058 : Cert := .node [(14285,.node []),(14322,.node []),(16113,.node [])]
theorem cert24_2058 : Common74.tested7 word24_2058 [16236, 6878, 5565, 7403, 12059, 15239, 1911, 8447] 65 tree24_2058 = true := by decide +kernel

def word24_2059 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 196, 208, 79]
def tree24_2059 : Cert := .node [(12154,.node []),(12218,.node [(16113,.node [])]),(12237,.node []),(12274,.node []),(12280,.node []),(14285,.node []),(14322,.node []),(15345,.node []),(16113,.node []),(16242,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2059 : Common74.tested7 word24_2059 [8044, 6878, 5565, 7403, 12059, 15239, 1911, 8447] 66 tree24_2059 = true := by decide +kernel

def word24_2060 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 200, 86, 197]
def tree24_2060 : Cert := .node [(8178,.node [(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(14266,.node [(15309,.node []),(15317,.node []),(15333,.node []),(15345,.node []),(15348,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16325,.node [])]),(14285,.node [(15858,.node [])]),(14322,.node [(15197,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(15197,.node [(15858,.node [])]),(15309,.node [(15858,.node [])]),(15317,.node [(15858,.node [])]),(15321,.node [(15858,.node [])]),(15333,.node []),(15345,.node []),(15348,.node []),(15858,.node [(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16325,.node [])]),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16325,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2060 : Common74.tested7 word24_2060 [8044, 10974, 3517, 13547, 12059, 15239, 1911, 4351] 66 tree24_2060 = true := by decide +kernel

def word24_2061 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 208, 77, 198]
def tree24_2061 : Cert := .node [(16333,.node []),(16370,.node []),(8141,.node [(15858,.node [])]),(8178,.node [(15197,.node []),(15695,.node []),(15821,.node []),(15965,.node [])]),(12237,.node []),(12274,.node []),(14285,.node [(15858,.node []),(16114,.node [])]),(14322,.node [(15821,.node []),(15965,.node []),(16077,.node [])]),(14328,.node [(16051,.node [])]),(15197,.node [(15858,.node []),(16114,.node [])]),(15213,.node []),(15214,.node []),(15225,.node []),(15228,.node [(16051,.node []),(16083,.node [])]),(15309,.node [(15858,.node [])]),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node []),(15345,.node []),(15346,.node [(15821,.node []),(15965,.node [])]),(15348,.node []),(15352,.node []),(15695,.node []),(15821,.node [(16306,.node [])]),(15858,.node [(16269,.node [])]),(15951,.node []),(15965,.node [(16306,.node [])]),(16051,.node [(16220,.node [])]),(16077,.node []),(16083,.node []),(16085,.node []),(16089,.node []),(16101,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16205,.node []),(16206,.node []),(16220,.node []),(16242,.node []),(16269,.node []),(16306,.node []),(16325,.node []),(16329,.node []),(16332,.node []),(16338,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_2061 : Common74.tested7 word24_2061 [12140, 6878, 3517, 11499, 14107, 15239, 1911, 4351] 66 tree24_2061 = true := by decide +kernel

def word24_2062 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 162, 208, 78, 197]
def tree24_2062 : Cert := .node [(16333,.node []),(8141,.node []),(8178,.node [(15695,.node []),(15821,.node []),(15951,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(12237,.node []),(14202,.node [(16085,.node [])]),(14266,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node [])]),(14285,.node []),(14322,.node [(15821,.node []),(15965,.node []),(16077,.node []),(16085,.node []),(16089,.node [])]),(14328,.node [(16085,.node [])]),(15166,.node [(16113,.node [])]),(15197,.node []),(15213,.node []),(15214,.node [(16113,.node [])]),(15225,.node [(16116,.node [])]),(15226,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node [])]),(15228,.node [(16113,.node [])]),(15309,.node []),(15317,.node []),(15321,.node []),(15333,.node []),(15340,.node []),(15345,.node []),(15348,.node [(15963,.node [])]),(15352,.node []),(15695,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16368,.node [])]),(15821,.node [(16242,.node [])]),(15903,.node [(16368,.node [])]),(15951,.node [(16368,.node [])]),(15963,.node [(16116,.node []),(16340,.node []),(16368,.node [])]),(15965,.node [(16242,.node []),(16368,.node [])]),(16077,.node [(16242,.node [])]),(16085,.node [(16218,.node []),(16242,.node [])]),(16089,.node [(16242,.node [])]),(16101,.node [(16218,.node [])]),(16113,.node [(16158,.node []),(16206,.node []),(16218,.node []),(16220,.node [])]),(16116,.node [(16218,.node [])]),(16158,.node []),(16205,.node []),(16206,.node []),(16218,.node []),(16220,.node []),(16242,.node []),(16269,.node []),(16325,.node []),(16329,.node []),(16332,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2062 : Common74.tested7 word24_2062 [8044, 10974, 3517, 11499, 14107, 15239, 1911, 4351] 66 tree24_2062 = true := by decide +kernel

def word24_2063 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 168, 194, 86, 197]
def tree24_2063 : Cert := .node [(15166,.node [(16113,.node [])]),(15197,.node [(15858,.node [])]),(15278,.node []),(15286,.node []),(15290,.node []),(15309,.node []),(15317,.node []),(15321,.node []),(15333,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15858,.node []),(16046,.node []),(16089,.node []),(16113,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_2063 : Common74.tested7 word24_2063 [8044, 9950, 3517, 14571, 12059, 15239, 1911, 4351] 66 tree24_2063 = true := by decide +kernel

def word24_2064 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 168, 194, 196, 86]
def tree24_2064 : Cert := .node [(15858,.node []),(16113,.node [])]
theorem cert24_2064 : Common74.tested7 word24_2064 [16236, 5854, 3517, 14571, 7963, 15239, 1911, 8447] 65 tree24_2064 = true := by decide +kernel

def word24_2065 : List Nat := [3, 5, 24, 96, 41, 50, 52, 81, 138, 140, 168, 194, 196, 87]
def tree24_2065 : Cert := .node [(15858,.node []),(16113,.node [])]
theorem cert24_2065 : Common74.tested7 word24_2065 [8044, 5854, 3517, 14571, 7963, 15239, 1911, 8447] 66 tree24_2065 = true := by decide +kernel

def part24_088 : List (List Nat) := [word24_2036,word24_2037,word24_2038,word24_2039,word24_2040,word24_2041,word24_2042,word24_2043,word24_2044,word24_2045,word24_2046,word24_2047,word24_2048,word24_2049,word24_2050,word24_2051,word24_2052,word24_2053,word24_2054,word24_2055,word24_2056,word24_2057,word24_2058,word24_2059,word24_2060,word24_2061,word24_2062,word24_2063,word24_2064,word24_2065]
theorem done24_088 (U : List Nat) (h : U ∈ part24_088) : fastFinish U = false := by
  simp only [part24_088,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_2036
  · exact Common74.sound _ _ _ _ cert24_2037
  · exact Common74.sound _ _ _ _ cert24_2038
  · exact Common74.sound _ _ _ _ cert24_2039
  · exact Common74.sound _ _ _ _ cert24_2040
  · exact Common74.sound _ _ _ _ cert24_2041
  · exact Common74.sound _ _ _ _ cert24_2042
  · exact Common74.sound _ _ _ _ cert24_2043
  · exact Common74.sound _ _ _ _ cert24_2044
  · exact Common74.sound _ _ _ _ cert24_2045
  · exact Common74.sound _ _ _ _ cert24_2046
  · exact Common74.sound _ _ _ _ cert24_2047
  · exact Common74.sound _ _ _ _ cert24_2048
  · exact Common74.sound _ _ _ _ cert24_2049
  · exact Common74.sound _ _ _ _ cert24_2050
  · exact Common74.sound _ _ _ _ cert24_2051
  · exact Common74.sound _ _ _ _ cert24_2052
  · exact Common74.sound _ _ _ _ cert24_2053
  · exact Common74.sound _ _ _ _ cert24_2054
  · exact Common74.sound _ _ _ _ cert24_2055
  · exact Common74.sound _ _ _ _ cert24_2056
  · exact Common74.sound _ _ _ _ cert24_2057
  · exact Common74.sound _ _ _ _ cert24_2058
  · exact Common74.sound _ _ _ _ cert24_2059
  · exact Common74.sound _ _ _ _ cert24_2060
  · exact Common74.sound _ _ _ _ cert24_2061
  · exact Common74.sound _ _ _ _ cert24_2062
  · exact Common74.sound _ _ _ _ cert24_2063
  · exact Common74.sound _ _ _ _ cert24_2064
  · exact Common74.sound _ _ _ _ cert24_2065
end Phase75
#print axioms Phase75.done24_088
