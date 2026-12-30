module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1947 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 164, 194, 208, 77, 142]
def tree24_1947 : Cert := .node [(14127,.node [(16368,.node [])]),(14173,.node [(15858,.node []),(16114,.node []),(16306,.node [])]),(14189,.node [(15858,.node []),(16306,.node [])]),(14201,.node [(14262,.node []),(15286,.node []),(15858,.node []),(16182,.node []),(16306,.node [])]),(14204,.node [(15858,.node []),(16306,.node [])]),(14262,.node [(15345,.node [])]),(14285,.node [(15286,.node []),(16182,.node [])]),(14293,.node []),(14300,.node [(15151,.node [])]),(14309,.node []),(14313,.node [(15286,.node []),(16182,.node [])]),(14321,.node [(15286,.node []),(16182,.node [])]),(14324,.node []),(14328,.node [(15151,.node []),(15286,.node []),(16182,.node [])]),(15151,.node [(16113,.node []),(16114,.node []),(16368,.node [])]),(15286,.node [(15345,.node []),(16113,.node []),(16368,.node [])]),(15317,.node [(15858,.node []),(16114,.node []),(16306,.node [])]),(15333,.node [(15858,.node []),(16306,.node [])]),(15345,.node [(15858,.node []),(16182,.node []),(16306,.node [])]),(15348,.node [(15858,.node []),(16306,.node [])]),(15858,.node []),(16113,.node []),(16114,.node []),(16182,.node []),(16244,.node []),(16306,.node []),(16368,.node [])]
theorem cert24_1947 : Common74.tested7 word24_1947 [12012, 7006, 3517, 3947, 13979, 15751, 9079, 4351] 66 tree24_1947 = true := by decide +kernel

def word24_1948 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 164, 194, 208, 78, 141]
def tree24_1948 : Cert := .node [(13818,.node []),(14173,.node []),(14189,.node [(15834,.node []),(15858,.node [])]),(14201,.node []),(14204,.node []),(14285,.node []),(14293,.node []),(14300,.node []),(14309,.node []),(14313,.node []),(14321,.node []),(14324,.node []),(14328,.node []),(14842,.node []),(15317,.node []),(15333,.node [(15834,.node [])]),(15345,.node []),(15348,.node []),(15834,.node []),(15858,.node []),(16113,.node []),(16244,.node []),(16368,.node [])]
theorem cert24_1948 : Common74.tested7 word24_1948 [7916, 11102, 3517, 3947, 13979, 15751, 9079, 4351] 66 tree24_1948 = true := by decide +kernel

def word24_1949 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 168, 194, 196, 77, 150]
def tree24_1949 : Cert := .node [(16237,.node []),(16238,.node []),(16249,.node []),(16357,.node []),(16358,.node []),(16369,.node [(15310,.node [])]),(16370,.node [(15309,.node [(13871,.node [])])]),(8045,.node [(14322,.node []),(15346,.node []),(16306,.node []),(16338,.node [])]),(8046,.node [(14321,.node []),(15345,.node []),(16305,.node []),(16337,.node [])]),(8057,.node [(14310,.node []),(15334,.node []),(15798,.node []),(16294,.node []),(16326,.node [])]),(8165,.node [(11258,.node []),(15338,.node []),(15346,.node []),(15352,.node [])]),(8166,.node [(14201,.node []),(15225,.node []),(15337,.node []),(15345,.node []),(15352,.node []),(16185,.node []),(16217,.node [])]),(8177,.node [(14190,.node []),(15214,.node []),(15310,.node []),(15334,.node []),(15338,.node []),(16174,.node []),(16206,.node [])]),(8178,.node [(14189,.node []),(15213,.node []),(15309,.node []),(15333,.node []),(15337,.node []),(15709,.node []),(16173,.node []),(16205,.node [])]),(11258,.node [(15829,.node []),(16085,.node []),(16293,.node []),(16325,.node [])]),(11770,.node []),(12141,.node []),(12142,.node []),(12153,.node []),(12154,.node []),(12261,.node []),(12262,.node []),(12273,.node [(15310,.node [])]),(12274,.node [(15309,.node [])]),(14189,.node [(15798,.node []),(16306,.node []),(16338,.node [])]),(14190,.node [(15829,.node []),(16305,.node []),(16337,.node [])]),(14201,.node [(15310,.node []),(15798,.node []),(16054,.node []),(16294,.node []),(16326,.node [])]),(14309,.node [(16338,.node [])]),(14310,.node [(15709,.node []),(16185,.node []),(16217,.node []),(16337,.node [])]),(14321,.node [(15310,.node []),(15798,.node []),(15822,.node []),(15836,.node []),(16174,.node []),(16206,.node []),(16326,.node [])]),(14322,.node [(15309,.node []),(15709,.node []),(15821,.node []),(15829,.node []),(15836,.node []),(15965,.node []),(16173,.node []),(16205,.node []),(16325,.node [])]),(15213,.node [(16306,.node []),(16338,.node [])]),(15214,.node [(16305,.node []),(16337,.node [])]),(15225,.node [(15798,.node []),(16294,.node []),(16326,.node [])]),(15309,.node [(15346,.node []),(15858,.node []),(16114,.node []),(16242,.node []),(16306,.node []),(16338,.node []),(16354,.node []),(16368,.node [])]),(15310,.node [(15345,.node []),(15857,.node []),(16113,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]),(15333,.node [(16306,.node []),(16338,.node [])]),(15334,.node [(16185,.node []),(16217,.node []),(16305,.node []),(16337,.node [])]),(15337,.node [(15798,.node []),(16054,.node []),(16294,.node []),(16306,.node []),(16326,.node []),(16338,.node [])]),(15338,.node [(15829,.node []),(16085,.node []),(16293,.node []),(16305,.node []),(16325,.node []),(16337,.node [])]),(15345,.node [(15798,.node []),(15822,.node []),(15836,.node []),(16174,.node []),(16206,.node []),(16294,.node []),(16326,.node [])]),(15346,.node [(15709,.node []),(15821,.node []),(15829,.node []),(15836,.node []),(16173,.node []),(16205,.node []),(16293,.node []),(16325,.node [])]),(15352,.node [(15798,.node []),(15829,.node []),(16293,.node []),(16294,.node []),(16325,.node []),(16326,.node [])]),(15709,.node []),(15725,.node []),(15726,.node []),(15737,.node []),(15740,.node []),(15798,.node []),(15821,.node []),(15822,.node []),(15829,.node []),(15836,.node []),(15845,.node []),(15846,.node []),(15849,.node []),(15850,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15965,.node []),(15981,.node []),(15982,.node []),(15993,.node []),(15996,.node []),(16054,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16173,.node []),(16174,.node []),(16185,.node []),(16205,.node []),(16206,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16233,.node []),(16234,.node []),(16236,.node []),(16241,.node []),(16242,.node []),(16248,.node []),(16293,.node []),(16294,.node []),(16305,.node []),(16306,.node []),(16325,.node []),(16326,.node []),(16337,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1949 : Common74.tested7 word24_1949 [12012, 7006, 1981, 11627, 7835, 15751, 9079, 4351] 66 tree24_1949 = true := by decide +kernel

def word24_1950 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 168, 194, 196, 85, 142]
def tree24_1950 : Cert := .node [(16237,.node []),(16249,.node []),(8045,.node [(14322,.node [])]),(8057,.node [(14310,.node [])]),(8165,.node [(11258,.node [])]),(8177,.node [(11215,.node []),(15934,.node [])]),(11215,.node [(14201,.node []),(14321,.node []),(16241,.node [])]),(11258,.node [(14127,.node []),(14247,.node [])]),(12141,.node [(14291,.node [])]),(12142,.node [(14259,.node [])]),(12153,.node [(14279,.node [])]),(12154,.node [(14247,.node [])]),(14127,.node [(15352,.node [])]),(14139,.node [(15309,.node [])]),(14189,.node []),(14201,.node []),(14247,.node [(15352,.node []),(15740,.node []),(15965,.node []),(15993,.node []),(16248,.node [])]),(14259,.node [(15309,.node []),(15740,.node []),(15981,.node []),(15996,.node []),(16236,.node [])]),(14279,.node [(15225,.node []),(15337,.node []),(15345,.node [(15934,.node [])]),(15352,.node []),(15740,.node []),(15934,.node []),(15993,.node []),(16248,.node [])]),(14291,.node [(15213,.node []),(15309,.node []),(15333,.node []),(15337,.node []),(15740,.node []),(15981,.node []),(15996,.node []),(16236,.node [])]),(14309,.node []),(14310,.node [(15709,.node []),(15737,.node []),(16185,.node []),(16217,.node [])]),(14321,.node [(15309,.node []),(15740,.node []),(15934,.node [])]),(14322,.node [(15309,.node []),(15709,.node []),(15725,.node []),(15737,.node []),(15740,.node []),(15965,.node []),(16173,.node []),(16205,.node [])]),(15213,.node []),(15225,.node []),(15309,.node []),(15333,.node []),(15337,.node []),(15345,.node [(15934,.node [])]),(15352,.node []),(15709,.node []),(15725,.node []),(15737,.node []),(15740,.node []),(15934,.node []),(15965,.node []),(15981,.node []),(15993,.node []),(15996,.node []),(16173,.node []),(16185,.node []),(16205,.node []),(16217,.node []),(16229,.node []),(16233,.node []),(16236,.node []),(16241,.node []),(16248,.node [])]
theorem cert24_1950 : Common74.tested7 word24_1950 [12012, 7006, 1981, 7531, 11931, 15751, 9079, 4351] 66 tree24_1950 = true := by decide +kernel

def word24_1951 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 168, 194, 196, 86, 141]
def tree24_1951 : Cert := .node [(16357,.node []),(16369,.node []),(7119,.node [(12273,.node []),(14321,.node []),(16113,.node []),(16368,.node [])]),(8165,.node []),(8166,.node []),(8177,.node [(15055,.node [])]),(8178,.node [(15055,.node []),(15309,.node [])]),(11770,.node [(14309,.node []),(15333,.node [])]),(12141,.node []),(12153,.node []),(12261,.node []),(12273,.node []),(14309,.node [(15802,.node []),(15834,.node [])]),(14321,.node [(15055,.node []),(15802,.node [])]),(15055,.node [(16241,.node []),(16368,.node [])]),(15275,.node [(15836,.node []),(15860,.node []),(16116,.node []),(16356,.node []),(16368,.node [])]),(15307,.node [(15860,.node []),(16116,.node [])]),(15309,.node [(15802,.node []),(15858,.node [])]),(15333,.node [(15802,.node []),(15834,.node [])]),(15345,.node [(15802,.node [])]),(15709,.node []),(15802,.node []),(15821,.node []),(15829,.node []),(15834,.node []),(15836,.node []),(15845,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15965,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16116,.node []),(16173,.node []),(16185,.node []),(16205,.node []),(16217,.node []),(16229,.node []),(16241,.node []),(16293,.node []),(16305,.node []),(16325,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_1951 : Common74.tested7 word24_1951 [7916, 11102, 1981, 7531, 11931, 15751, 9079, 4351] 66 tree24_1951 = true := by decide +kernel

def word24_1952 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 176, 194, 196, 77, 142]
def tree24_1952 : Cert := .node [(14285,.node []),(15709,.node []),(15725,.node []),(15726,.node []),(15737,.node []),(15740,.node [])]
theorem cert24_1952 : Common74.tested7 word24_1952 [12012, 7006, 1981, 3947, 15515, 15751, 9079, 4351] 66 tree24_1952 = true := by decide +kernel

def word24_1953 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 176, 194, 196, 78, 141]
def tree24_1953 : Cert := .node [(11770,.node [(14285,.node [])]),(13818,.node []),(14285,.node [(15290,.node []),(15738,.node [])]),(14842,.node []),(15290,.node [(15725,.node [])]),(15709,.node []),(15725,.node []),(15737,.node []),(15738,.node []),(15740,.node [])]
theorem cert24_1953 : Common74.tested7 word24_1953 [7916, 11102, 1981, 3947, 15515, 15751, 9079, 4351] 66 tree24_1953 = true := by decide +kernel

def word24_1954 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 145, 194, 196, 208, 46, 141]
def tree24_1954 : Cert := .node [(14330,.node []),(6138,.node [(15829,.node [])]),(10234,.node []),(13306,.node []),(13818,.node []),(14074,.node [(15829,.node [])]),(14173,.node [(16114,.node [])]),(14201,.node []),(14202,.node []),(14266,.node [(15829,.node []),(15857,.node [])]),(14285,.node [(15346,.node [])]),(14293,.node []),(14298,.node []),(14300,.node []),(14313,.node []),(14314,.node [(15829,.node [])]),(14321,.node []),(14322,.node []),(14328,.node []),(14842,.node []),(15322,.node [(16113,.node [])]),(15346,.node []),(15829,.node [(16114,.node [])]),(15857,.node []),(16113,.node []),(16114,.node []),(16368,.node [])]
theorem cert24_1954 : Common74.tested7 word24_1954 [7916, 11614, 3005, 3947, 13979, 12167, 12663, 4351] 66 tree24_1954 = true := by decide +kernel

def word24_1955 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 194, 77, 204]
def tree24_1955 : Cert := .node [(14173,.node []),(14262,.node []),(14285,.node [(15858,.node [])]),(14293,.node []),(14300,.node []),(15197,.node [(15858,.node [])]),(15858,.node []),(15996,.node []),(16054,.node []),(16085,.node []),(16092,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16182,.node []),(16213,.node []),(16220,.node []),(16306,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1955 : Common74.tested7 word24_1955 [11244, 13918, 3517, 3947, 15515, 15239, 1911, 4351] 66 tree24_1955 = true := by decide +kernel

def word24_1956 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 194, 196, 77]
def tree24_1956 : Cert := .node [(14262,.node []),(14293,.node []),(15858,.node []),(16054,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node [])]
theorem cert24_1956 : Common74.tested7 word24_1956 [7148, 13918, 3517, 8043, 15515, 15239, 1911, 8447] 65 tree24_1956 = true := by decide +kernel

def word24_1957 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 196, 77, 202]
def tree24_1957 : Cert := .node [(8118,.node []),(8149,.node []),(14173,.node [(15858,.node []),(16306,.node [])]),(15709,.node []),(15740,.node [(16101,.node [])]),(15858,.node []),(15864,.node []),(16054,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16157,.node []),(16182,.node []),(16188,.node []),(16213,.node []),(16306,.node []),(16312,.node []),(16337,.node [])]
theorem cert24_1957 : Common74.tested7 word24_1957 [11244, 7774, 9661, 3947, 15515, 15239, 1911, 4351] 66 tree24_1957 = true := by decide +kernel

def word24_1958 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 196, 78, 201]
def tree24_1958 : Cert := .node [(16310,.node []),(16341,.node []),(8118,.node []),(8149,.node []),(12214,.node []),(12245,.node [(14842,.node [])]),(14262,.node []),(14285,.node [(15858,.node [])]),(14293,.node [(14842,.node [])]),(14842,.node [(16213,.node [])]),(15166,.node [(16113,.node [])]),(15262,.node []),(15286,.node []),(15290,.node []),(15317,.node []),(15798,.node []),(15821,.node []),(15829,.node []),(15846,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16182,.node []),(16213,.node []),(16269,.node []),(16277,.node []),(16278,.node []),(16294,.node []),(16306,.node []),(16308,.node []),(16325,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_1958 : Common74.tested7 word24_1958 [7148, 11870, 9661, 3947, 15515, 15239, 1911, 4351] 66 tree24_1958 = true := by decide +kernel

def word24_1959 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 196, 200, 77]
def tree24_1959 : Cert := .node [(12214,.node []),(12245,.node []),(16113,.node []),(16337,.node [])]
theorem cert24_1959 : Common74.tested7 word24_1959 [7148, 15966, 5565, 3947, 15515, 15239, 1911, 8447] 65 tree24_1959 = true := by decide +kernel

def word24_1960 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 196, 200, 78]
def tree24_1960 : Cert := .node [(12214,.node []),(12245,.node [])]
theorem cert24_1960 : Common74.tested7 word24_1960 [15340, 7774, 5565, 3947, 15515, 15239, 1911, 8447] 65 tree24_1960 = true := by decide +kernel

def word24_1961 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 196, 200, 79]
def tree24_1961 : Cert := .node [(12214,.node [(16113,.node [])]),(12245,.node [(14842,.node []),(15858,.node [])]),(14842,.node []),(15290,.node []),(15858,.node []),(16113,.node []),(16306,.node []),(16337,.node [])]
theorem cert24_1961 : Common74.tested7 word24_1961 [7148, 7774, 5565, 3947, 15515, 15239, 1911, 8447] 66 tree24_1961 = true := by decide +kernel

def word24_1962 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 200, 77, 198]
def tree24_1962 : Cert := .node [(14173,.node [(15858,.node []),(16306,.node [])]),(14262,.node [(15695,.node []),(15981,.node []),(16105,.node []),(16113,.node [])]),(14285,.node [(15858,.node [])]),(14293,.node [(15726,.node []),(15850,.node []),(15858,.node []),(15919,.node [])]),(14300,.node [(15858,.node []),(15919,.node [])]),(15197,.node [(15858,.node [])]),(15695,.node [(16116,.node [])]),(15726,.node [(16085,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16337,.node [])]),(15850,.node [(16213,.node [])]),(15858,.node [(15981,.node []),(16205,.node [])]),(15919,.node []),(15981,.node [(16306,.node [])]),(16054,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16105,.node [(16182,.node [])]),(16113,.node [(16174,.node [])]),(16116,.node []),(16174,.node []),(16182,.node []),(16205,.node []),(16213,.node []),(16298,.node []),(16306,.node []),(16329,.node []),(16337,.node [])]
theorem cert24_1962 : Common74.tested7 word24_1962 [11244, 7774, 3517, 10091, 15515, 15239, 1911, 4351] 66 tree24_1962 = true := by decide +kernel

def word24_1963 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 161, 200, 78, 197]
def tree24_1963 : Cert := .node [(14173,.node [(14842,.node []),(15290,.node []),(15858,.node []),(16306,.node [])]),(14262,.node [(15981,.node []),(16105,.node []),(16113,.node [])]),(14285,.node [(15858,.node [])]),(14293,.node [(14842,.node []),(15098,.node []),(15858,.node [])]),(14300,.node [(15858,.node [])]),(14842,.node [(16205,.node []),(16213,.node [])]),(15098,.node [(16213,.node [])]),(15166,.node [(16105,.node []),(16113,.node [])]),(15197,.node [(15858,.node [])]),(15290,.node [(15981,.node [])]),(15322,.node []),(15858,.node [(15981,.node []),(16205,.node [])]),(15981,.node [(16306,.node [])]),(16054,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16105,.node [(16182,.node [])]),(16113,.node []),(16116,.node []),(16182,.node []),(16205,.node []),(16213,.node []),(16306,.node []),(16329,.node []),(16337,.node [])]
theorem cert24_1963 : Common74.tested7 word24_1963 [7148, 11870, 3517, 10091, 15515, 15239, 1911, 4351] 66 tree24_1963 = true := by decide +kernel

def word24_1964 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 168, 193, 77, 198]
def tree24_1964 : Cert := .node [(15197,.node [(15858,.node []),(16114,.node [])]),(15286,.node []),(15309,.node []),(15310,.node []),(15317,.node []),(15324,.node []),(15821,.node []),(15822,.node []),(15829,.node []),(15849,.node []),(15850,.node []),(15857,.node []),(15858,.node []),(16054,.node []),(16105,.node []),(16106,.node []),(16113,.node []),(16114,.node []),(16269,.node []),(16270,.node []),(16277,.node []),(16278,.node []),(16297,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16329,.node []),(16330,.node []),(16337,.node []),(16338,.node [])]
theorem cert24_1964 : Common74.tested7 word24_1964 [10220, 7774, 3517, 11115, 15515, 15239, 1911, 4351] 66 tree24_1964 = true := by decide +kernel

def word24_1965 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 168, 194, 77, 197]
def tree24_1965 : Cert := .node [(15197,.node [(15858,.node []),(16114,.node [])]),(15709,.node []),(15857,.node []),(15858,.node []),(15993,.node []),(16054,.node []),(16113,.node []),(16114,.node []),(16157,.node []),(16217,.node []),(16305,.node []),(16306,.node []),(16337,.node []),(16338,.node [])]
theorem cert24_1965 : Common74.tested7 word24_1965 [4076, 13918, 3517, 11115, 15515, 15239, 1911, 4351] 66 tree24_1965 = true := by decide +kernel

def word24_1966 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 168, 194, 196, 77]
def tree24_1966 : Cert := .node [(15709,.node []),(15857,.node []),(15858,.node []),(16054,.node []),(16113,.node []),(16114,.node [])]
theorem cert24_1966 : Common74.tested7 word24_1966 [8172, 13918, 3517, 7019, 15515, 15239, 1911, 8447] 65 tree24_1966 = true := by decide +kernel

def word24_1967 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 168, 196, 77, 195]
def tree24_1967 : Cert := .node [(11770,.node [(15317,.node [])]),(12190,.node []),(12218,.node []),(15286,.node [(15709,.node []),(15737,.node [])]),(15317,.node []),(15709,.node []),(15737,.node []),(15821,.node []),(15822,.node []),(15829,.node []),(15836,.node []),(15849,.node []),(15850,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(16054,.node []),(16113,.node []),(16114,.node []),(16157,.node []),(16185,.node []),(16269,.node []),(16270,.node []),(16277,.node []),(16278,.node []),(16284,.node []),(16297,.node []),(16298,.node []),(16305,.node []),(16306,.node []),(16312,.node []),(16337,.node []),(16338,.node [])]
theorem cert24_1967 : Common74.tested7 word24_1967 [4076, 7774, 9661, 11115, 15515, 15239, 1911, 4351] 66 tree24_1967 = true := by decide +kernel

def word24_1968 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 193, 200, 77, 166]
def tree24_1968 : Cert := .node []
theorem cert24_1968 : Common74.tested7 word24_1968 [11244, 7774, 3517, 10091, 15515, 8071, 9079, 4351] 66 tree24_1968 = true := by decide +kernel

def word24_1969 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 193, 200, 78, 165]
def tree24_1969 : Cert := .node [(14173,.node [(14842,.node []),(15290,.node []),(15858,.node []),(16306,.node [])]),(14262,.node [(15725,.node []),(15981,.node [])]),(14285,.node [(15858,.node [])]),(14293,.node [(14842,.node []),(15858,.node [])]),(14300,.node [(15858,.node [])]),(14842,.node [(16205,.node []),(16213,.node [])]),(15166,.node []),(15197,.node [(15858,.node [])]),(15290,.node [(15981,.node [])]),(15725,.node [(16054,.node []),(16306,.node [])]),(15858,.node [(15981,.node []),(16173,.node []),(16205,.node [])]),(15981,.node [(16306,.node [])]),(16054,.node []),(16116,.node []),(16173,.node []),(16182,.node []),(16205,.node []),(16213,.node []),(16306,.node [])]
theorem cert24_1969 : Common74.tested7 word24_1969 [7148, 11870, 3517, 10091, 15515, 8071, 9079, 4351] 66 tree24_1969 = true := by decide +kernel

def word24_1970 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 193, 200, 102, 141]
def tree24_1970 : Cert := .node [(14173,.node []),(14266,.node [(14293,.node []),(16116,.node []),(16213,.node [])]),(14285,.node []),(14293,.node [(15290,.node [])]),(14298,.node []),(14300,.node []),(15197,.node []),(15290,.node [(16116,.node []),(16213,.node [])]),(15322,.node []),(16116,.node []),(16173,.node []),(16205,.node []),(16213,.node [])]
theorem cert24_1970 : Common74.tested7 word24_1970 [7148, 11870, 3517, 5995, 15515, 12167, 9079, 4351] 66 tree24_1970 = true := by decide +kernel

def word24_1971 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 194, 196, 77, 169]
def tree24_1971 : Cert := .node [(14173,.node [(15858,.node [])]),(15286,.node []),(15317,.node []),(15709,.node [(16102,.node [])]),(15857,.node []),(15858,.node []),(16054,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node [])]
theorem cert24_1971 : Common74.tested7 word24_1971 [4076, 14942, 9661, 3947, 15515, 8071, 9079, 4351] 66 tree24_1971 = true := by decide +kernel

def word24_1972 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 148, 196, 200, 77, 163]
def tree24_1972 : Cert := .node [(11770,.node [(14293,.node [])]),(12218,.node []),(14262,.node [(16113,.node [])]),(14293,.node [(15864,.node [])]),(15197,.node []),(15709,.node []),(15740,.node []),(15864,.node []),(16113,.node []),(16312,.node []),(16337,.node [])]
theorem cert24_1972 : Common74.tested7 word24_1972 [4076, 7774, 10685, 10091, 15515, 8071, 9079, 4351] 66 tree24_1972 = true := by decide +kernel

def word24_1973 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 161, 194, 196, 77, 156]
def tree24_1973 : Cert := .node [(16370,.node []),(8178,.node [(15309,.node [])]),(12274,.node []),(14322,.node [(15309,.node []),(15709,.node []),(16101,.node [])]),(15197,.node [(15857,.node []),(15858,.node []),(16354,.node [])]),(15228,.node []),(15286,.node []),(15309,.node [(16114,.node []),(16242,.node [])]),(15317,.node []),(15324,.node []),(15334,.node [(16113,.node []),(16120,.node [])]),(15346,.node [(15709,.node []),(16101,.node [])]),(15348,.node []),(15352,.node [(16101,.node []),(16102,.node [])]),(15709,.node [(16114,.node [])]),(15857,.node []),(15858,.node []),(15996,.node []),(16054,.node []),(16085,.node []),(16092,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16120,.node []),(16182,.node []),(16213,.node []),(16220,.node []),(16230,.node []),(16242,.node []),(16244,.node []),(16306,.node []),(16337,.node []),(16338,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1973 : Common74.tested7 word24_1973 [11756, 14942, 1981, 3947, 7835, 15751, 9079, 4351] 66 tree24_1973 = true := by decide +kernel

def word24_1974 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 161, 194, 196, 92, 141]
def tree24_1974 : Cert := .node [(8178,.node []),(14842,.node [(16085,.node []),(16213,.node [])]),(15303,.node [(16120,.node [])]),(15317,.node [(15610,.node [])]),(15334,.node []),(15348,.node []),(15352,.node []),(15610,.node [(16213,.node [])]),(15834,.node []),(15857,.node []),(15858,.node []),(16085,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16116,.node []),(16120,.node []),(16213,.node []),(16230,.node []),(16244,.node []),(16337,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1974 : Common74.tested7 word24_1974 [7660, 14942, 1981, 3947, 11931, 15751, 9079, 4351] 66 tree24_1974 = true := by decide +kernel

def word24_1975 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 161, 196, 200, 77, 150]
def tree24_1975 : Cert := .node [(14173,.node []),(14262,.node [(15981,.node []),(16105,.node [])]),(14285,.node []),(14293,.node []),(14300,.node []),(15709,.node []),(15981,.node []),(16077,.node []),(16085,.node []),(16101,.node []),(16105,.node []),(16113,.node []),(16116,.node []),(16205,.node []),(16213,.node []),(16329,.node []),(16337,.node [])]
theorem cert24_1975 : Common74.tested7 word24_1975 [11756, 7774, 3005, 10091, 7835, 15751, 9079, 4351] 66 tree24_1975 = true := by decide +kernel

def word24_1976 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 146, 161, 196, 200, 78, 149]
def tree24_1976 : Cert := .node [(11770,.node [(14293,.node []),(16213,.node [])]),(13818,.node [(16213,.node [])]),(14173,.node [(14842,.node [])]),(14204,.node []),(14262,.node [(15737,.node []),(15981,.node [])]),(14285,.node []),(14293,.node [(14842,.node []),(15738,.node [])]),(14300,.node []),(14324,.node []),(14328,.node []),(14842,.node [(15709,.node []),(16205,.node []),(16213,.node [])]),(15678,.node []),(15709,.node []),(15725,.node []),(15726,.node []),(15737,.node []),(15738,.node []),(15740,.node []),(15981,.node []),(16182,.node []),(16205,.node []),(16213,.node []),(16236,.node []),(16244,.node [])]
theorem cert24_1976 : Common74.tested7 word24_1976 [7660, 11870, 3005, 10091, 7835, 15751, 9079, 4351] 66 tree24_1976 = true := by decide +kernel

def part24_085 : List (List Nat) := [word24_1947,word24_1948,word24_1949,word24_1950,word24_1951,word24_1952,word24_1953,word24_1954,word24_1955,word24_1956,word24_1957,word24_1958,word24_1959,word24_1960,word24_1961,word24_1962,word24_1963,word24_1964,word24_1965,word24_1966,word24_1967,word24_1968,word24_1969,word24_1970,word24_1971,word24_1972,word24_1973,word24_1974,word24_1975,word24_1976]
theorem done24_085 (U : List Nat) (h : U ∈ part24_085) : fastFinish U = false := by
  simp only [part24_085,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1947
  · exact Common74.sound _ _ _ _ cert24_1948
  · exact Common74.sound _ _ _ _ cert24_1949
  · exact Common74.sound _ _ _ _ cert24_1950
  · exact Common74.sound _ _ _ _ cert24_1951
  · exact Common74.sound _ _ _ _ cert24_1952
  · exact Common74.sound _ _ _ _ cert24_1953
  · exact Common74.sound _ _ _ _ cert24_1954
  · exact Common74.sound _ _ _ _ cert24_1955
  · exact Common74.sound _ _ _ _ cert24_1956
  · exact Common74.sound _ _ _ _ cert24_1957
  · exact Common74.sound _ _ _ _ cert24_1958
  · exact Common74.sound _ _ _ _ cert24_1959
  · exact Common74.sound _ _ _ _ cert24_1960
  · exact Common74.sound _ _ _ _ cert24_1961
  · exact Common74.sound _ _ _ _ cert24_1962
  · exact Common74.sound _ _ _ _ cert24_1963
  · exact Common74.sound _ _ _ _ cert24_1964
  · exact Common74.sound _ _ _ _ cert24_1965
  · exact Common74.sound _ _ _ _ cert24_1966
  · exact Common74.sound _ _ _ _ cert24_1967
  · exact Common74.sound _ _ _ _ cert24_1968
  · exact Common74.sound _ _ _ _ cert24_1969
  · exact Common74.sound _ _ _ _ cert24_1970
  · exact Common74.sound _ _ _ _ cert24_1971
  · exact Common74.sound _ _ _ _ cert24_1972
  · exact Common74.sound _ _ _ _ cert24_1973
  · exact Common74.sound _ _ _ _ cert24_1974
  · exact Common74.sound _ _ _ _ cert24_1975
  · exact Common74.sound _ _ _ _ cert24_1976
end Phase75
#print axioms Phase75.done24_085
