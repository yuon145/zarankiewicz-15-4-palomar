module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_2198 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 164, 176, 86, 197]
def tree24_2198 : Cert := .node [(15354,.node []),(16369,.node []),(16376,.node [(15703,.node [(13238,.node [])])]),(7162,.node [(15703,.node [])]),(7674,.node [(16337,.node [])]),(8170,.node [(15703,.node [])]),(8177,.node [(15830,.node [])]),(8184,.node [(15703,.node []),(15830,.node [])]),(11258,.node []),(11763,.node []),(12273,.node []),(12280,.node [(15703,.node [])]),(13302,.node [(16185,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]),(13306,.node [(16305,.node [])]),(13814,.node [(16185,.node []),(16233,.node []),(16241,.node []),(16248,.node []),(16281,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node [])]),(14310,.node [(15857,.node []),(15864,.node []),(16113,.node []),(16120,.node []),(16281,.node [])]),(14321,.node [(15290,.node []),(15830,.node [])]),(14324,.node [(15290,.node []),(15731,.node [])]),(14328,.node [(15703,.node []),(15731,.node []),(15830,.node [])]),(14842,.node [(16337,.node [])]),(15094,.node [(15731,.node [(16344,.node [])]),(16185,.node []),(16233,.node []),(16241,.node []),(16248,.node []),(16281,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node [])]),(15098,.node [(15703,.node []),(15731,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node [])]),(15198,.node [(15857,.node []),(16113,.node []),(16305,.node [])]),(15226,.node [(15606,.node []),(16113,.node [])]),(15290,.node [(15703,.node [(16113,.node [])]),(16113,.node []),(16337,.node [])]),(15310,.node [(15857,.node []),(16113,.node []),(16185,.node []),(16305,.node [])]),(15318,.node [(15857,.node []),(15864,.node []),(16113,.node []),(16120,.node []),(16185,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]),(15322,.node [(15857,.node []),(16113,.node []),(16305,.node [])]),(15338,.node [(16113,.node [])]),(15345,.node [(15830,.node [])]),(15346,.node [(16281,.node [])]),(15352,.node [(15703,.node []),(15830,.node [])]),(15606,.node []),(15703,.node [(15864,.node []),(16113,.node []),(16120,.node []),(16248,.node []),(16312,.node []),(16344,.node []),(16360,.node []),(16368,.node [])]),(15731,.node [(16344,.node [])]),(15830,.node [(16185,.node []),(16233,.node []),(16241,.node []),(16248,.node [])]),(15857,.node []),(15858,.node []),(15864,.node []),(16113,.node []),(16120,.node []),(16185,.node []),(16233,.node []),(16241,.node []),(16248,.node []),(16281,.node []),(16305,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_2198 : Common74.tested7 word24_2198 [8044, 11934, 2557, 15531, 10075, 13255, 3895, 4351] 66 tree24_2198 = true := by decide +kernel

def word24_2199 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 164, 208, 53, 198]
def tree24_2199 : Cert := .node [(8177,.node [(15951,.node [])]),(8184,.node []),(11763,.node []),(11770,.node [(16277,.node [])]),(12206,.node []),(15738,.node [(16277,.node [])]),(15827,.node [(16173,.node []),(16188,.node [])]),(15857,.node [(15951,.node [])]),(15858,.node [(16157,.node [])]),(15864,.node []),(15951,.node [(16305,.node [])]),(16102,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16157,.node []),(16173,.node []),(16174,.node []),(16185,.node []),(16188,.node []),(16269,.node []),(16277,.node []),(16281,.node []),(16293,.node []),(16294,.node []),(16300,.node []),(16305,.node []),(16308,.node []),(16312,.node [])]
theorem cert24_2199 : Common74.tested7 word24_2199 [12140, 7838, 2557, 15531, 10075, 11207, 5943, 4351] 66 tree24_2199 = true := by decide +kernel

def word24_2200 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 164, 208, 54, 197]
def tree24_2200 : Cert := .node [(16369,.node []),(16376,.node []),(7162,.node [(16157,.node []),(16269,.node []),(16277,.node [])]),(7674,.node [(16277,.node [])]),(8110,.node []),(8170,.node []),(8177,.node []),(8184,.node []),(12273,.node [(15166,.node [])]),(12280,.node []),(13302,.node [(16281,.node [])]),(13306,.node [(16269,.node []),(16277,.node [])]),(13814,.node [(16281,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(14310,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15166,.node [(15857,.node []),(16113,.node []),(16329,.node []),(16337,.node [])]),(15226,.node [(16113,.node []),(16116,.node []),(16269,.node []),(16277,.node [])]),(15345,.node []),(15352,.node []),(15857,.node []),(15864,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16157,.node []),(16173,.node []),(16185,.node []),(16188,.node []),(16233,.node []),(16241,.node []),(16248,.node []),(16269,.node []),(16277,.node []),(16281,.node []),(16293,.node []),(16300,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_2200 : Common74.tested7 word24_2200 [8044, 11934, 2557, 15531, 10075, 11207, 5943, 4351] 66 tree24_2200 = true := by decide +kernel

def word24_2201 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 164, 208, 102, 149]
def tree24_2201 : Cert := .node [(16369,.node []),(16376,.node []),(7162,.node [(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node [])]),(7667,.node []),(7674,.node [(16277,.node [])]),(8110,.node [(15345,.node [])]),(8170,.node []),(8177,.node []),(8184,.node []),(12273,.node [(15678,.node [])]),(12280,.node []),(13306,.node [(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node [])]),(13811,.node [(16188,.node []),(16269,.node []),(16300,.node []),(16308,.node []),(16312,.node [])]),(13814,.node [(16185,.node []),(16269,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]),(13818,.node [(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node [])]),(14314,.node []),(14321,.node [(15678,.node [])]),(14324,.node []),(14328,.node []),(15226,.node [(16113,.node []),(16116,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node [])]),(15345,.node [(15678,.node []),(16188,.node [])]),(15352,.node []),(15678,.node [(16337,.node [])]),(15731,.node [(16269,.node [])]),(15738,.node [(16277,.node [])]),(15857,.node []),(15864,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16157,.node []),(16173,.node []),(16185,.node []),(16188,.node []),(16233,.node []),(16234,.node []),(16241,.node []),(16248,.node []),(16269,.node []),(16277,.node []),(16281,.node []),(16293,.node []),(16300,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_2201 : Common74.tested7 word24_2201 [8044, 11934, 2557, 15531, 5979, 11207, 10039, 4351] 66 tree24_2201 = true := by decide +kernel

def word24_2202 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 176, 196, 53, 198]
def tree24_2202 : Cert := .node []
theorem cert24_2202 : Common74.tested7 word24_2202 [12140, 7838, 1533, 15531, 11099, 11207, 5943, 4351] 66 tree24_2202 = true := by decide +kernel

def word24_2203 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 176, 196, 86, 165]
def tree24_2203 : Cert := .node [(6138,.node [(15703,.node []),(15975,.node []),(16157,.node []),(16269,.node []),(16277,.node [])]),(7674,.node [(16277,.node [])]),(7926,.node [(16281,.node [])]),(7930,.node [(15703,.node []),(16277,.node [])]),(8122,.node [(15703,.node [])]),(11763,.node []),(13818,.node [(16157,.node []),(16277,.node [])]),(14286,.node [(15731,.node []),(15857,.node []),(16113,.node []),(16185,.node []),(16305,.node [])]),(14314,.node [(15703,.node [(16113,.node [])]),(16113,.node []),(16116,.node []),(16157,.node []),(16277,.node [])]),(14321,.node [(15830,.node []),(16102,.node [])]),(14328,.node [(15703,.node []),(15830,.node []),(15975,.node []),(16102,.node [])]),(14838,.node [(16185,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]),(15606,.node []),(15703,.node [(16113,.node []),(16120,.node []),(16312,.node [])]),(15731,.node [(16269,.node [])]),(15830,.node [(16185,.node [])]),(15857,.node []),(15858,.node [(16157,.node [])]),(15864,.node []),(15975,.node [(16281,.node [])]),(16102,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16157,.node []),(16185,.node []),(16269,.node []),(16277,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]
theorem cert24_2203 : Common74.tested7 word24_2203 [8044, 11934, 1533, 15531, 11099, 7111, 10039, 4351] 66 tree24_2203 = true := by decide +kernel

def word24_2204 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 176, 196, 102, 149]
def tree24_2204 : Cert := .node [(14330,.node []),(6138,.node [(16277,.node [])]),(7667,.node [(16269,.node [])]),(7674,.node [(16277,.node [])]),(7923,.node [(16157,.node []),(16269,.node []),(16277,.node []),(16281,.node [])]),(7926,.node [(16281,.node [])]),(7930,.node [(16277,.node [])]),(8122,.node [(15703,.node [])]),(10234,.node []),(13306,.node [(16277,.node []),(16305,.node [])]),(13811,.node [(16269,.node [])]),(13818,.node [(16157,.node []),(16277,.node [])]),(14067,.node [(16269,.node [])]),(14074,.node []),(14202,.node []),(14266,.node []),(14298,.node [(15857,.node [])]),(14314,.node [(15703,.node []),(16113,.node []),(16116,.node []),(16277,.node [])]),(14321,.node [(15710,.node [])]),(14322,.node [(16269,.node [])]),(14328,.node [(15703,.node [])]),(15703,.node [(16120,.node []),(16312,.node [])]),(15710,.node [(16113,.node []),(16305,.node [])]),(15731,.node [(16269,.node [])]),(15738,.node [(16277,.node [])]),(15857,.node []),(15864,.node []),(15987,.node [(16269,.node [])]),(15994,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16157,.node []),(16185,.node []),(16186,.node []),(16269,.node []),(16277,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]
theorem cert24_2204 : Common74.tested7 word24_2204 [8044, 11934, 1533, 15531, 7003, 11207, 10039, 4351] 66 tree24_2204 = true := by decide +kernel

def word24_2205 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 196, 208, 53, 166]
def tree24_2205 : Cert := .node [(11258,.node []),(15226,.node [(16113,.node [])]),(15345,.node [(15994,.node [])]),(15346,.node []),(15352,.node []),(15738,.node []),(15857,.node []),(15864,.node []),(15994,.node []),(16113,.node []),(16120,.node []),(16185,.node []),(16186,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]
theorem cert24_2205 : Common74.tested7 word24_2205 [12140, 7838, 2557, 15531, 10075, 4039, 13111, 4351] 66 tree24_2205 = true := by decide +kernel

def word24_2206 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 140, 196, 208, 54, 165]
def tree24_2206 : Cert := .node [(7162,.node []),(13814,.node [(16185,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]),(14842,.node [(16305,.node [])]),(15278,.node [(15857,.node []),(16113,.node [])]),(15338,.node [(16113,.node [])]),(15345,.node []),(15352,.node []),(15857,.node []),(15864,.node []),(16113,.node []),(16120,.node []),(16185,.node []),(16281,.node []),(16305,.node []),(16312,.node [])]
theorem cert24_2206 : Common74.tested7 word24_2206 [8044, 11934, 2557, 15531, 10075, 4039, 13111, 4351] 66 tree24_2206 = true := by decide +kernel

def word24_2207 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 162, 196, 53, 204]
def tree24_2207 : Cert := .node [(14322,.node []),(15994,.node []),(16113,.node []),(16120,.node []),(16186,.node []),(16312,.node [])]
theorem cert24_2207 : Common74.tested7 word24_2207 [12140, 15006, 1533, 7851, 11611, 11207, 5943, 4351] 66 tree24_2207 = true := by decide +kernel

def word24_2208 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 162, 196, 92, 165]
def tree24_2208 : Cert := .node [(13299,.node [(16312,.node [])]),(13306,.node []),(14074,.node []),(14266,.node [(15345,.node [])]),(14322,.node []),(14835,.node [(16312,.node [])]),(15219,.node []),(15345,.node []),(15352,.node []),(15858,.node []),(16113,.node []),(16120,.node []),(16242,.node []),(16312,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2208 : Common74.tested7 word24_2208 [8044, 15006, 1533, 11947, 11611, 7111, 10039, 4351] 66 tree24_2208 = true := by decide +kernel

def word24_2209 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 164, 168, 86, 197]
def tree24_2209 : Cert := .node [(6134,.node []),(6138,.node []),(13814,.node [(16312,.node []),(16353,.node [])]),(14167,.node [(16120,.node []),(16312,.node [])]),(14183,.node []),(14195,.node []),(14198,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(16113,.node []),(16120,.node []),(16227,.node []),(16312,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2209 : Common74.tested7 word24_2209 [8044, 11934, 2557, 13995, 11611, 13255, 3895, 4351] 66 tree24_2209 = true := by decide +kernel

def word24_2210 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 164, 208, 46, 197]
def tree24_2210 : Cert := .node [(6134,.node []),(6138,.node []),(7674,.node []),(8177,.node []),(13814,.node []),(14183,.node []),(14198,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(15857,.node []),(15864,.node []),(16241,.node [])]
theorem cert24_2210 : Common74.tested7 word24_2210 [8044, 11934, 2557, 11947, 13659, 11207, 5943, 4351] 66 tree24_2210 = true := by decide +kernel

def word24_2211 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 164, 208, 77, 166]
def tree24_2211 : Cert := .node [(8177,.node [(15151,.node [])]),(11770,.node []),(15151,.node [(15857,.node []),(15858,.node []),(16337,.node [])]),(15345,.node []),(15352,.node []),(15850,.node [(16277,.node [])]),(15857,.node []),(15858,.node []),(15864,.node []),(16277,.node []),(16337,.node [])]
theorem cert24_2211 : Common74.tested7 word24_2211 [12140, 7838, 2557, 11947, 13659, 7111, 10039, 4351] 66 tree24_2211 = true := by decide +kernel

def word24_2212 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 164, 208, 102, 141]
def tree24_2212 : Cert := .node [(16369,.node []),(6131,.node []),(6134,.node []),(6138,.node [(16277,.node [])]),(7667,.node []),(7674,.node [(16277,.node [])]),(8051,.node []),(8177,.node []),(12273,.node [(15790,.node [])]),(13306,.node [(16241,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16353,.node [])]),(14314,.node [(15345,.node []),(16277,.node [])]),(14321,.node [(15226,.node []),(15790,.node [])]),(14324,.node [(15226,.node [])]),(14328,.node []),(14842,.node [(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node [])]),(15226,.node [(16277,.node [])]),(15345,.node [(15790,.node [])]),(15352,.node []),(15790,.node [(16337,.node [])]),(15850,.node [(16277,.node [])]),(15857,.node []),(15864,.node []),(16113,.node []),(16116,.node []),(16241,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2212 : Common74.tested7 word24_2212 [8044, 11934, 2557, 7851, 13659, 11207, 10039, 4351] 66 tree24_2212 = true := by decide +kernel

def word24_2213 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 168, 196, 53, 198]
def tree24_2213 : Cert := .node [(14322,.node [(16269,.node [])]),(15994,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16186,.node []),(16269,.node []),(16312,.node [])]
theorem cert24_2213 : Common74.tested7 word24_2213 [12140, 7838, 1533, 15019, 11611, 11207, 5943, 4351] 66 tree24_2213 = true := by decide +kernel

def word24_2214 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 168, 196, 86, 165]
def tree24_2214 : Cert := .node [(13302,.node [(16312,.node [])]),(13306,.node []),(14838,.node [(16312,.node [])]),(15191,.node []),(15207,.node []),(15219,.node []),(15222,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15975,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16199,.node []),(16227,.node []),(16269,.node []),(16312,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2214 : Common74.tested7 word24_2214 [8044, 11934, 1533, 15019, 11611, 7111, 10039, 4351] 66 tree24_2214 = true := by decide +kernel

def word24_2215 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 176, 196, 77, 166]
def tree24_2215 : Cert := .node [(8177,.node []),(11763,.node []),(11770,.node [(16277,.node [])]),(12119,.node []),(15151,.node []),(15222,.node []),(15345,.node []),(15348,.node [(15795,.node [])]),(15352,.node [(15795,.node []),(16151,.node [])]),(15795,.node [(16340,.node [])]),(15850,.node [(16277,.node [])]),(15857,.node []),(15858,.node [(16277,.node [])]),(15864,.node [(16151,.node []),(16277,.node [])]),(16151,.node []),(16213,.node []),(16214,.node []),(16277,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_2215 : Common74.tested7 word24_2215 [12140, 7838, 1533, 11947, 14683, 7111, 10039, 4351] 66 tree24_2215 = true := by decide +kernel

def word24_2216 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 176, 196, 78, 165]
def tree24_2216 : Cert := .node [(6138,.node [(15767,.node []),(16277,.node [])]),(11763,.node []),(12273,.node []),(13302,.node [(16305,.node [])]),(13306,.node [(16277,.node []),(16305,.node [])]),(13818,.node [(16277,.node [])]),(14321,.node []),(14328,.node [(15767,.node [])]),(15606,.node []),(15767,.node []),(15795,.node []),(16113,.node []),(16116,.node []),(16277,.node []),(16305,.node [])]
theorem cert24_2216 : Common74.tested7 word24_2216 [8044, 11934, 1533, 11947, 14683, 7111, 10039, 4351] 66 tree24_2216 = true := by decide +kernel

def word24_2217 : List Nat := [3, 5, 24, 96, 41, 50, 74, 81, 138, 148, 176, 196, 102, 141]
def tree24_2217 : Cert := .node [(14330,.node []),(15866,.node [(16277,.node [])]),(16369,.node []),(6131,.node [(15822,.node []),(16340,.node [])]),(6138,.node [(16213,.node []),(16277,.node []),(16337,.node []),(16340,.node [])]),(7667,.node []),(7674,.node [(16277,.node [])]),(8023,.node [(14314,.node []),(14328,.node []),(15802,.node [])]),(8051,.node []),(8177,.node [(14298,.node [])]),(10234,.node []),(11770,.node [(16277,.node [])]),(12273,.node []),(13306,.node [(16213,.node []),(16241,.node []),(16277,.node []),(16305,.node []),(16337,.node []),(16340,.node []),(16353,.node [])]),(13818,.node [(16213,.node []),(16277,.node []),(16337,.node []),(16340,.node [])]),(14067,.node [(15822,.node [])]),(14074,.node []),(14202,.node [(15345,.node []),(15348,.node [])]),(14266,.node [(15345,.node []),(15348,.node [])]),(14298,.node [(15345,.node []),(15348,.node []),(15857,.node []),(16353,.node [])]),(14314,.node [(15345,.node []),(15348,.node []),(16213,.node []),(16277,.node []),(16337,.node []),(16340,.node [])]),(14321,.node [(15226,.node []),(15710,.node []),(15822,.node []),(15830,.node []),(15834,.node [])]),(14322,.node []),(14328,.node [(15830,.node [])]),(14838,.node [(16305,.node [])]),(14842,.node [(16277,.node []),(16305,.node [])]),(15226,.node [(16277,.node [])]),(15345,.node [(15802,.node [])]),(15348,.node [(15802,.node [])]),(15352,.node []),(15603,.node [(16277,.node []),(16340,.node [])]),(15606,.node [(16337,.node [])]),(15610,.node [(16213,.node []),(16277,.node []),(16337,.node []),(16340,.node [])]),(15710,.node [(16113,.node []),(16305,.node [])]),(15738,.node [(16277,.node [])]),(15802,.node [(16213,.node []),(16277,.node []),(16337,.node []),(16340,.node [])]),(15822,.node [(16113,.node []),(16305,.node [])]),(15830,.node [(16113,.node []),(16305,.node [])]),(15834,.node [(16113,.node []),(16116,.node []),(16277,.node []),(16305,.node [])]),(15850,.node [(16277,.node [])]),(15857,.node []),(15858,.node [(16277,.node [])]),(15864,.node [(16277,.node [])]),(15987,.node []),(16113,.node []),(16116,.node []),(16213,.node []),(16241,.node []),(16242,.node []),(16277,.node []),(16305,.node []),(16337,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_2217 : Common74.tested7 word24_2217 [8044, 11934, 1533, 7851, 14683, 11207, 10039, 4351] 66 tree24_2217 = true := by decide +kernel

def word24_2218 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 77, 226]
def tree24_2218 : Cert := .node [(14300,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(15324,.node []),(15345,.node []),(15348,.node []),(15829,.node []),(15845,.node []),(15857,.node []),(15860,.node []),(16085,.node []),(16220,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_2218 : Common74.tested7 word24_2218 [12012, 7582, 9085, 11947, 14683, 6087, 3895, 4351] 66 tree24_2218 = true := by decide +kernel

def word24_2219 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 78, 225]
def tree24_2219 : Cert := .node [(6138,.node []),(14014,.node [(15345,.node []),(15857,.node [])]),(14074,.node []),(14313,.node []),(14314,.node []),(14321,.node []),(14322,.node []),(15337,.node []),(15345,.node []),(15857,.node []),(16337,.node [])]
theorem cert24_2219 : Common74.tested7 word24_2219 [7916, 11678, 9085, 11947, 14683, 6087, 3895, 4351] 66 tree24_2219 = true := by decide +kernel

def word24_2220 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 102, 201]
def tree24_2220 : Cert := .node [(13302,.node []),(14046,.node []),(14070,.node []),(14322,.node []),(14324,.node []),(15063,.node []),(15070,.node []),(15079,.node []),(15091,.node []),(15094,.node []),(15310,.node [(15603,.node [])]),(15334,.node []),(15348,.node []),(15575,.node []),(15591,.node []),(15603,.node []),(15606,.node []),(15860,.node []),(15966,.node []),(16085,.node []),(16086,.node []),(16340,.node [])]
theorem cert24_2220 : Common74.tested7 word24_2220 [7916, 11678, 9085, 7851, 14683, 10183, 3895, 4351] 66 tree24_2220 = true := by decide +kernel

def word24_2221 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 108, 195]
def tree24_2221 : Cert := .node [(7147,.node [(16085,.node []),(16086,.node []),(16340,.node [])]),(10234,.node []),(13302,.node []),(14070,.node [(15289,.node [])]),(14265,.node [(15094,.node []),(15334,.node []),(15606,.node []),(15860,.node [])]),(14314,.node []),(14322,.node []),(14324,.node [(15275,.node [])]),(14328,.node [(15063,.node []),(15575,.node [])]),(15063,.node [(15352,.node [])]),(15079,.node []),(15083,.node [(16340,.node [])]),(15091,.node [(16220,.node []),(16340,.node [])]),(15094,.node []),(15275,.node [(15606,.node []),(15860,.node []),(16340,.node [])]),(15289,.node [(15575,.node []),(15591,.node []),(15603,.node []),(15606,.node []),(16086,.node [])]),(15334,.node []),(15338,.node [(15575,.node []),(16085,.node [])]),(15348,.node []),(15352,.node [(15575,.node []),(16085,.node []),(16086,.node [])]),(15575,.node []),(15591,.node []),(15603,.node [(16220,.node [])]),(15606,.node []),(15860,.node []),(16085,.node []),(16086,.node []),(16220,.node []),(16340,.node [])]
theorem cert24_2221 : Common74.tested7 word24_2221 [7916, 7582, 9085, 11947, 14683, 10183, 3895, 4351] 66 tree24_2221 = true := by decide +kernel

def word24_2222 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 193, 46]
def tree24_2222 : Cert := .node [(10234,.node []),(11243,.node [(16085,.node [(13238,.node []),(14194,.node [])]),(16340,.node [])]),(13302,.node []),(14324,.node []),(15079,.node []),(15094,.node []),(15334,.node []),(15348,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]
theorem cert24_2222 : Common74.tested7 word24_2222 [12012, 7582, 4989, 7851, 14683, 6087, 12087, 8447] 65 tree24_2222 = true := by decide +kernel

def word24_2223 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 193, 78]
def tree24_2223 : Cert := .node [(10234,.node [])]
theorem cert24_2223 : Common74.tested7 word24_2223 [12012, 7582, 4989, 7851, 14683, 14279, 3895, 8447] 65 tree24_2223 = true := by decide +kernel

def word24_2224 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 193, 102]
def tree24_2224 : Cert := .node [(13302,.node []),(14324,.node []),(15063,.node []),(15079,.node []),(15091,.node []),(15094,.node []),(15334,.node []),(15348,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]
theorem cert24_2224 : Common74.tested7 word24_2224 [12012, 7582, 4989, 16043, 14683, 6087, 3895, 8447] 65 tree24_2224 = true := by decide +kernel

def word24_2225 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 193, 108]
def tree24_2225 : Cert := .node [(11243,.node [(16085,.node [(14194,.node [])]),(16340,.node [])]),(13302,.node []),(14324,.node []),(15063,.node []),(15079,.node []),(15091,.node []),(15094,.node []),(15334,.node []),(15348,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]
theorem cert24_2225 : Common74.tested7 word24_2225 [12012, 15774, 4989, 7851, 14683, 6087, 3895, 8447] 65 tree24_2225 = true := by decide +kernel

def word24_2226 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 193, 110]
def tree24_2226 : Cert := .node [(10234,.node []),(11243,.node [(16085,.node []),(16340,.node [])]),(13302,.node []),(14324,.node []),(15063,.node []),(15079,.node []),(15091,.node [(16340,.node [])]),(15094,.node []),(15334,.node []),(15348,.node []),(15860,.node []),(16085,.node []),(16340,.node [])]
theorem cert24_2226 : Common74.tested7 word24_2226 [12012, 7582, 4989, 7851, 14683, 6087, 3895, 8447] 66 tree24_2226 = true := by decide +kernel

def word24_2227 : List Nat := [3, 5, 24, 96, 41, 50, 74, 84, 137, 146, 148, 164, 194, 77]
def tree24_2227 : Cert := .node [(15860,.node [])]
theorem cert24_2227 : Common74.tested7 word24_2227 [7916, 11678, 4989, 7851, 14683, 14279, 3895, 8447] 65 tree24_2227 = true := by decide +kernel

def part24_094 : List (List Nat) := [word24_2198,word24_2199,word24_2200,word24_2201,word24_2202,word24_2203,word24_2204,word24_2205,word24_2206,word24_2207,word24_2208,word24_2209,word24_2210,word24_2211,word24_2212,word24_2213,word24_2214,word24_2215,word24_2216,word24_2217,word24_2218,word24_2219,word24_2220,word24_2221,word24_2222,word24_2223,word24_2224,word24_2225,word24_2226,word24_2227]
theorem done24_094 (U : List Nat) (h : U ∈ part24_094) : fastFinish U = false := by
  simp only [part24_094,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_2198
  · exact Common74.sound _ _ _ _ cert24_2199
  · exact Common74.sound _ _ _ _ cert24_2200
  · exact Common74.sound _ _ _ _ cert24_2201
  · exact Common74.sound _ _ _ _ cert24_2202
  · exact Common74.sound _ _ _ _ cert24_2203
  · exact Common74.sound _ _ _ _ cert24_2204
  · exact Common74.sound _ _ _ _ cert24_2205
  · exact Common74.sound _ _ _ _ cert24_2206
  · exact Common74.sound _ _ _ _ cert24_2207
  · exact Common74.sound _ _ _ _ cert24_2208
  · exact Common74.sound _ _ _ _ cert24_2209
  · exact Common74.sound _ _ _ _ cert24_2210
  · exact Common74.sound _ _ _ _ cert24_2211
  · exact Common74.sound _ _ _ _ cert24_2212
  · exact Common74.sound _ _ _ _ cert24_2213
  · exact Common74.sound _ _ _ _ cert24_2214
  · exact Common74.sound _ _ _ _ cert24_2215
  · exact Common74.sound _ _ _ _ cert24_2216
  · exact Common74.sound _ _ _ _ cert24_2217
  · exact Common74.sound _ _ _ _ cert24_2218
  · exact Common74.sound _ _ _ _ cert24_2219
  · exact Common74.sound _ _ _ _ cert24_2220
  · exact Common74.sound _ _ _ _ cert24_2221
  · exact Common74.sound _ _ _ _ cert24_2222
  · exact Common74.sound _ _ _ _ cert24_2223
  · exact Common74.sound _ _ _ _ cert24_2224
  · exact Common74.sound _ _ _ _ cert24_2225
  · exact Common74.sound _ _ _ _ cert24_2226
  · exact Common74.sound _ _ _ _ cert24_2227
end Phase75
#print axioms Phase75.done24_094
