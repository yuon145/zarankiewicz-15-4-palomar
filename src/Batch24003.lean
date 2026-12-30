module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0077 : List Nat := [3, 5, 24, 40, 73, 82, 100, 138, 140, 145, 161, 194, 54, 116]
def tree24_0077 : Cert := .node [(8178,.node []),(8184,.node [(15959,.node [])]),(12274,.node []),(12280,.node []),(15290,.node [(15959,.node []),(16213,.node []),(16217,.node [])]),(15703,.node [(16058,.node []),(16312,.node [])]),(15830,.node []),(15959,.node [(16312,.node [])]),(16058,.node [(16213,.node [])]),(16086,.node []),(16211,.node [(16312,.node [])]),(16213,.node [(16306,.node []),(16312,.node [])]),(16217,.node [(16306,.node [])]),(16306,.node []),(16312,.node []),(16338,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0077 : Common74.tested7 word24_0077 [14828, 10078, 3773, 15971, 3547, 2999, 6031, 12415] 66 tree24_0077 = true := by decide +kernel

def word24_0078 : List Nat := [3, 5, 24, 40, 73, 82, 100, 138, 140, 145, 193, 224, 54, 54]
def tree24_0078 : Cert := .node [(15289,.node []),(15290,.node []),(16298,.node [])]
theorem cert24_0078 : Common74.tested7 word24_0078 [14828, 3934, 3773, 15971, 3547, 1975, 13199, 12415] 66 tree24_0078 = true := by decide +kernel

def word24_0079 : List Nat := [3, 5, 24, 40, 73, 82, 100, 138, 140, 145, 194, 224, 53, 54]
def tree24_0079 : Cert := .node [(16370,.node [(14173,.node []),(16157,.node [])]),(8178,.node [(14173,.node []),(16157,.node [])]),(12274,.node [(14173,.node []),(16157,.node [])]),(13305,.node [(15830,.node []),(16086,.node []),(16338,.node []),(16340,.node [])]),(13308,.node [(16338,.node [])]),(14173,.node [(14322,.node []),(15346,.node []),(15858,.node []),(16114,.node []),(16242,.node []),(16306,.node []),(16338,.node []),(16354,.node []),(16368,.node [])]),(14204,.node [(16338,.node [])]),(14266,.node [(15965,.node []),(16213,.node [])]),(14300,.node [(15345,.node []),(15346,.node []),(16242,.node [])]),(14314,.node [(15965,.node []),(16213,.node [])]),(14322,.node [(15965,.node []),(16157,.node []),(16213,.node [])]),(14328,.node [(16213,.node [])]),(14838,.node [(15289,.node []),(16157,.node []),(16188,.node [])]),(15094,.node []),(15097,.node [(15830,.node [])]),(15100,.node []),(15289,.node [(15734,.node []),(15830,.node []),(15858,.node []),(15990,.node []),(16086,.node []),(16242,.node []),(16244,.node []),(16338,.node []),(16340,.node []),(16354,.node [])]),(15290,.node [(16213,.node []),(16244,.node []),(16340,.node [])]),(15292,.node [(15734,.node []),(15858,.node []),(16242,.node []),(16338,.node []),(16354,.node [])]),(15345,.node [(16186,.node []),(16188,.node [])]),(15346,.node [(16157,.node []),(16188,.node [])]),(15348,.node [(16186,.node [])]),(15734,.node [(16157,.node [])]),(15830,.node [(16157,.node []),(16188,.node [])]),(15858,.node [(16157,.node [])]),(15965,.node [(16306,.node [])]),(15990,.node []),(15996,.node []),(16086,.node []),(16114,.node [(16157,.node [])]),(16157,.node [(16242,.node []),(16306,.node []),(16338,.node []),(16354,.node []),(16368,.node [])]),(16186,.node [(16213,.node []),(16340,.node [])]),(16188,.node [(16338,.node [])]),(16213,.node [(16306,.node [])]),(16242,.node []),(16244,.node []),(16306,.node []),(16338,.node []),(16340,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_0079 : Common74.tested7 word24_0079 [11756, 7006, 3773, 15971, 3547, 1975, 13199, 12415] 66 tree24_0079 = true := by decide +kernel

def word24_0080 : List Nat := [3, 5, 24, 40, 73, 82, 100, 138, 148, 161, 193, 208, 46, 54]
def tree24_0080 : Cert := .node [(15319,.node []),(15347,.node []),(7127,.node [(15864,.node [])]),(7155,.node [(14324,.node [])]),(9711,.node []),(11119,.node []),(11223,.node []),(11251,.node []),(13271,.node []),(13287,.node []),(13299,.node []),(13302,.node []),(13799,.node []),(13814,.node []),(14247,.node []),(14262,.node [(15225,.node [])]),(14309,.node []),(14324,.node []),(14807,.node []),(14835,.node []),(14841,.node []),(15063,.node [(15352,.node []),(15864,.node []),(16360,.node []),(16368,.node [])]),(15091,.node []),(15191,.node []),(15207,.node []),(15219,.node []),(15222,.node []),(15225,.node []),(15255,.node []),(15283,.node []),(15290,.node []),(15303,.node []),(15315,.node []),(15317,.node []),(15318,.node []),(15331,.node []),(15338,.node []),(15345,.node []),(15346,.node []),(15352,.node []),(15864,.node []),(16325,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0080 : Common74.tested7 word24_0080 [14828, 3934, 3773, 12131, 5851, 3511, 13199, 12415] 66 tree24_0080 = true := by decide +kernel

def word24_0081 : List Nat := [3, 5, 24, 40, 73, 82, 100, 138, 148, 161, 194, 224, 30, 53]
def tree24_0081 : Cert := .node [(13803,.node []),(14173,.node [(14835,.node []),(15731,.node []),(15843,.node []),(15858,.node [])]),(14189,.node []),(14201,.node []),(14204,.node [(14779,.node []),(14835,.node [])]),(14328,.node []),(14779,.node [(15740,.node []),(16236,.node []),(16244,.node [])]),(14827,.node []),(14835,.node []),(14841,.node []),(15213,.node []),(15345,.node []),(15675,.node []),(15709,.node []),(15723,.node []),(15725,.node []),(15731,.node []),(15734,.node []),(15737,.node []),(15740,.node []),(15843,.node []),(15858,.node []),(16236,.node []),(16244,.node []),(16368,.node [])]
theorem cert24_0081 : Common74.tested7 word24_0081 [7660, 11102, 3773, 12131, 3803, 5559, 13199, 12415] 66 tree24_0081 = true := by decide +kernel

def word24_0082 : List Nat := [3, 5, 24, 40, 73, 82, 100, 138, 148, 164, 193, 208, 46, 51]
def tree24_0082 : Cert := .node [(11195,.node [(13806,.node []),(13814,.node []),(14324,.node [])]),(13271,.node [(15864,.node [])]),(13287,.node [(15864,.node [])]),(13299,.node [(13758,.node []),(13820,.node []),(15864,.node [])]),(13302,.node [(14841,.node []),(15864,.node [])]),(13758,.node [(14835,.node []),(15091,.node []),(15283,.node [])]),(13799,.node [(15864,.node [])]),(13806,.node [(15283,.node [])]),(13814,.node [(14201,.node []),(14841,.node []),(15283,.node [])]),(13820,.node [(14835,.node []),(15063,.node []),(15091,.node []),(15283,.node [])]),(14201,.node [(14262,.node [])]),(14247,.node [(14841,.node []),(15864,.node [])]),(14262,.node [(14835,.node []),(14841,.node [])]),(14309,.node [(15864,.node [])]),(14324,.node [(14835,.node []),(14841,.node [])]),(14807,.node [(15864,.node [])]),(14835,.node []),(14841,.node []),(15063,.node [(15864,.node [])]),(15091,.node []),(15255,.node [(15864,.node [])]),(15283,.node []),(15864,.node [])]
theorem cert24_0082 : Common74.tested7 word24_0082 [7148, 3934, 11453, 12131, 5851, 3511, 13199, 12415] 66 tree24_0082 = true := by decide +kernel

def word24_0083 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 138, 145, 164, 196, 54, 178]
def tree24_0083 : Cert := .node [(14171,.node []),(14187,.node []),(14201,.node []),(14202,.node []),(14262,.node [(15337,.node [])]),(14283,.node []),(14291,.node []),(14294,.node []),(14298,.node []),(14307,.node []),(14313,.node []),(14321,.node []),(14322,.node []),(14324,.node []),(14328,.node []),(15337,.node []),(15707,.node []),(15845,.node []),(15903,.node []),(16053,.node []),(16101,.node []),(16113,.node []),(16116,.node []),(16155,.node []),(16217,.node []),(16329,.node []),(16337,.node []),(16340,.node []),(16344,.node []),(16353,.node []),(16356,.node [])]
theorem cert24_0083 : Common74.tested7 word24_0083 [15676, 3822, 9181, 16067, 3515, 2935, 14095, 4351] 66 tree24_0083 = true := by decide +kernel

def word24_0084 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 138, 148, 164, 193, 54, 178]
def tree24_0084 : Cert := .node [(8165,.node [(15738,.node [])]),(8169,.node [(15286,.node [])]),(8180,.node [(15723,.node [])]),(8184,.node [(15271,.node [])]),(12261,.node [(15738,.node [])]),(12265,.node [(15286,.node [])]),(12276,.node [(15723,.node [])]),(12280,.node [(15271,.node [])]),(15271,.node [(15864,.node [])]),(15286,.node [(15849,.node [])]),(15333,.node [(15738,.node [])]),(15337,.node []),(15348,.node [(15723,.node [])]),(15352,.node []),(15723,.node []),(15738,.node []),(15845,.node []),(15849,.node []),(15860,.node []),(15864,.node [])]
theorem cert24_0084 : Common74.tested7 word24_0084 [14140, 3822, 10717, 16067, 3515, 2935, 14095, 4351] 66 tree24_0084 = true := by decide +kernel

def word24_0085 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 138, 148, 164, 196, 51, 178]
def tree24_0085 : Cert := .node [(14171,.node []),(14187,.node []),(14201,.node []),(14202,.node []),(14231,.node []),(14247,.node []),(14261,.node []),(14262,.node []),(14294,.node []),(14298,.node []),(14322,.node []),(14324,.node [(15707,.node [])]),(14328,.node [(15255,.node [])]),(15255,.node []),(15707,.node []),(16151,.node []),(16155,.node []),(16217,.node []),(16277,.node []),(16340,.node []),(16344,.node [])]
theorem cert24_0085 : Common74.tested7 word24_0085 [12092, 3822, 12765, 16067, 3515, 2935, 14095, 4351] 66 tree24_0085 = true := by decide +kernel

def word24_0086 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 138, 148, 164, 208, 51, 166]
def tree24_0086 : Cert := .node [(8057,.node [(14294,.node [])]),(8184,.node []),(12273,.node []),(14261,.node []),(14262,.node []),(14294,.node [(15225,.node [])]),(14322,.node []),(14324,.node []),(15225,.node []),(15352,.node []),(15858,.node []),(15993,.node []),(16120,.node []),(16241,.node []),(16305,.node []),(16306,.node []),(16368,.node [])]
theorem cert24_0086 : Common74.tested7 word24_0086 [12092, 3822, 6621, 16067, 9659, 2935, 14095, 4351] 66 tree24_0086 = true := by decide +kernel

def word24_0087 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 138, 148, 164, 208, 54, 163]
def tree24_0087 : Cert := .node [(16369,.node []),(16376,.node []),(8057,.node []),(8169,.node []),(8177,.node []),(8184,.node []),(12273,.node []),(12280,.node []),(14202,.node [(15845,.node [])]),(14261,.node []),(14262,.node []),(14294,.node []),(14298,.node [(15845,.node [])]),(14309,.node [(15352,.node []),(15738,.node []),(15834,.node []),(15858,.node []),(15864,.node [])]),(14321,.node []),(14322,.node [(15845,.node [])]),(14324,.node []),(14328,.node [(15845,.node [])]),(15345,.node []),(15352,.node []),(15738,.node [(15845,.node []),(16113,.node []),(16325,.node []),(16353,.node [])]),(15834,.node [(15993,.node [])]),(15845,.node [(16186,.node []),(16248,.node []),(16282,.node []),(16306,.node []),(16312,.node [])]),(15857,.node []),(15858,.node [(15993,.node [])]),(15864,.node []),(15993,.node []),(16105,.node []),(16113,.node []),(16120,.node []),(16186,.node []),(16241,.node []),(16248,.node []),(16282,.node []),(16305,.node []),(16306,.node []),(16312,.node []),(16325,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0087 : Common74.tested7 word24_0087 [7996, 3822, 10717, 16067, 9659, 2935, 14095, 4351] 66 tree24_0087 = true := by decide +kernel

def word24_0088 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 30, 225]
def tree24_0088 : Cert := .node [(14201,.node []),(14202,.node []),(14298,.node []),(14322,.node []),(14328,.node []),(15225,.node []),(15226,.node []),(15337,.node []),(15345,.node []),(15352,.node []),(15737,.node []),(15738,.node []),(15864,.node []),(15993,.node []),(15994,.node []),(16120,.node [])]
theorem cert24_0088 : Common74.tested7 word24_0088 [7996, 10990, 9693, 12227, 11451, 4983, 7951, 4351] 66 tree24_0088 = true := by decide +kernel

def word24_0089 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 54, 201]
def tree24_0089 : Cert := .node []
theorem cert24_0089 : Common74.tested7 word24_0089 [7996, 10990, 9693, 8131, 11451, 9079, 7951, 4351] 66 tree24_0089 = true := by decide +kernel

def word24_0090 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 86, 169]
def tree24_0090 : Cert := .node [(14202,.node [(15845,.node []),(16101,.node [])]),(14294,.node []),(14298,.node [(16101,.node [])]),(14309,.node [(16114,.node []),(16120,.node [])]),(14321,.node []),(14322,.node [(16101,.node [])]),(14328,.node [(16101,.node [])]),(15225,.node [(15830,.node []),(16086,.node [])]),(15318,.node [(15857,.node []),(15864,.node [])]),(15333,.node []),(15337,.node [(15830,.node [])]),(15345,.node [(15830,.node [])]),(15346,.node []),(15352,.node [(15830,.node [])]),(15830,.node []),(15845,.node []),(15857,.node []),(15858,.node []),(15864,.node []),(16086,.node []),(16101,.node []),(16113,.node []),(16114,.node []),(16120,.node [])]
theorem cert24_0090 : Common74.tested7 word24_0090 [7996, 10990, 9693, 8131, 11451, 4983, 12047, 4351] 66 tree24_0090 = true := by decide +kernel

def word24_0091 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 193, 30]
def tree24_0091 : Cert := .node [(14328,.node []),(15352,.node []),(15738,.node []),(15864,.node []),(15993,.node []),(16120,.node [])]
theorem cert24_0091 : Common74.tested7 word24_0091 [12092, 6894, 5597, 8131, 7355, 13175, 12047, 8447] 65 tree24_0091 = true := by decide +kernel

def word24_0092 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 193, 54]
def tree24_0092 : Cert := .node []
theorem cert24_0092 : Common74.tested7 word24_0092 [12092, 6894, 5597, 16323, 7355, 4983, 12047, 8447] 65 tree24_0092 = true := by decide +kernel

def word24_0093 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 193, 62]
def tree24_0093 : Cert := .node [(14262,.node [(15993,.node [])]),(14324,.node []),(14328,.node []),(15285,.node [(15738,.node [])]),(15348,.node []),(15352,.node []),(15738,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_0093 : Common74.tested7 word24_0093 [12092, 6894, 5597, 8131, 7355, 4983, 12047, 8447] 66 tree24_0093 = true := by decide +kernel

def word24_0094 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 194, 53]
def tree24_0094 : Cert := .node [(15352,.node []),(16116,.node [])]
theorem cert24_0094 : Common74.tested7 word24_0094 [7996, 10990, 5597, 16323, 7355, 4983, 12047, 8447] 65 tree24_0094 = true := by decide +kernel

def word24_0095 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 164, 194, 61]
def tree24_0095 : Cert := .node [(14322,.node []),(15226,.node []),(15322,.node []),(15346,.node []),(15352,.node []),(15858,.node []),(16054,.node []),(16086,.node []),(16114,.node []),(16116,.node [])]
theorem cert24_0095 : Common74.tested7 word24_0095 [7996, 10990, 5597, 8131, 7355, 4983, 12047, 8447] 66 tree24_0095 = true := by decide +kernel

def word24_0096 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 193, 46, 180]
def tree24_0096 : Cert := .node [(8118,.node []),(8180,.node []),(15285,.node [(15834,.node [])]),(15286,.node []),(15348,.node []),(15798,.node []),(15830,.node []),(15834,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16116,.node [])]
theorem cert24_0096 : Common74.tested7 word24_0096 [14140, 10990, 3549, 12227, 7355, 2935, 14095, 4351] 66 tree24_0096 = true := by decide +kernel

def word24_0097 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 193, 54, 172]
def tree24_0097 : Cert := .node [(12214,.node []),(12276,.node []),(12280,.node []),(15285,.node [(15738,.node []),(15834,.node [])]),(15286,.node [(15993,.node [])]),(15348,.node []),(15352,.node []),(15738,.node []),(15798,.node []),(15830,.node [(15993,.node [])]),(15834,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16054,.node []),(16116,.node []),(16120,.node [])]
theorem cert24_0097 : Common74.tested7 word24_0097 [14140, 10990, 3549, 8131, 11451, 2935, 14095, 4351] 66 tree24_0097 = true := by decide +kernel

def word24_0098 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 194, 53, 172]
def tree24_0098 : Cert := .node [(12274,.node []),(14201,.node []),(14202,.node []),(14261,.node []),(14262,.node []),(14309,.node [(15226,.node [])]),(14313,.node [(16054,.node [])]),(14321,.node []),(14324,.node [(15979,.node [])]),(14328,.node []),(15226,.node []),(15352,.node []),(15979,.node []),(16054,.node []),(16116,.node []),(16234,.node []),(16242,.node []),(16294,.node []),(16306,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0098 : Common74.tested7 word24_0098 [12092, 13038, 3549, 8131, 11451, 2935, 14095, 4351] 66 tree24_0098 = true := by decide +kernel

def word24_0099 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 196, 46, 177]
def tree24_0099 : Cert := .node [(8169,.node []),(8177,.node []),(12280,.node []),(14262,.node [(15337,.node []),(16105,.node [])]),(14294,.node []),(14298,.node []),(14322,.node []),(14324,.node []),(15262,.node []),(15337,.node [(15798,.node [])]),(15345,.node []),(15798,.node []),(15830,.node []),(15834,.node []),(15858,.node []),(15860,.node []),(16023,.node []),(16030,.node []),(16105,.node []),(16113,.node []),(16278,.node []),(16282,.node []),(16306,.node []),(16340,.node []),(16344,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0099 : Common74.tested7 word24_0099 [7996, 10990, 9693, 12227, 7355, 2935, 14095, 4351] 66 tree24_0099 = true := by decide +kernel

def word24_0100 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 196, 51, 172]
def tree24_0100 : Cert := .node [(8184,.node [(16023,.node [])]),(12273,.node []),(14202,.node []),(14262,.node []),(14294,.node []),(14298,.node []),(14322,.node []),(14324,.node []),(14328,.node [(16023,.node [])]),(15798,.node []),(15830,.node []),(15834,.node []),(15858,.node []),(15860,.node []),(16023,.node []),(16278,.node []),(16282,.node []),(16306,.node []),(16340,.node []),(16344,.node []),(16368,.node [])]
theorem cert24_0100 : Common74.tested7 word24_0100 [12092, 10990, 5597, 8131, 11451, 2935, 14095, 4351] 66 tree24_0100 = true := by decide +kernel

def word24_0101 : List Nat := [3, 5, 24, 40, 74, 76, 81, 97, 146, 148, 162, 196, 54, 169]
def tree24_0101 : Cert := .node [(12273,.node []),(12280,.node []),(15225,.node [(15767,.node []),(15783,.node []),(15830,.node []),(15834,.node []),(16023,.node []),(16030,.node [])]),(15262,.node [(15845,.node []),(15857,.node []),(16113,.node [])]),(15337,.node [(15767,.node []),(15830,.node []),(16023,.node [])]),(15345,.node [(15830,.node []),(15834,.node []),(16030,.node [])]),(15352,.node [(15767,.node []),(15815,.node []),(15827,.node []),(15830,.node []),(16023,.node [])]),(15738,.node [(16023,.node [])]),(15767,.node []),(15783,.node []),(15797,.node []),(15798,.node []),(15815,.node [(16120,.node [])]),(15827,.node []),(15830,.node []),(15834,.node []),(15843,.node []),(15845,.node [(16030,.node [])]),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16023,.node []),(16030,.node []),(16113,.node []),(16120,.node [])]
theorem cert24_0101 : Common74.tested7 word24_0101 [7996, 10990, 9693, 8131, 11451, 2935, 14095, 4351] 66 tree24_0101 = true := by decide +kernel

def word24_0102 : List Nat := [3, 5, 24, 40, 74, 76, 81, 138, 145, 161, 196, 224, 54, 54]
def tree24_0102 : Cert := .node [(13306,.node [(16101,.node [])]),(14201,.node []),(15286,.node []),(16101,.node []),(16181,.node [])]
theorem cert24_0102 : Common74.tested7 word24_0102 [15548, 3950, 3037, 16195, 3771, 1527, 13199, 12415] 66 tree24_0102 = true := by decide +kernel

def word24_0103 : List Nat := [3, 5, 24, 40, 74, 76, 81, 138, 148, 161, 196, 224, 51, 54]
def tree24_0103 : Cert := .node [(13246,.node []),(13278,.node []),(13306,.node [(16101,.node [])]),(13308,.node []),(14046,.node [(15345,.node []),(16241,.node []),(16337,.node []),(16353,.node [])]),(14201,.node []),(14238,.node []),(14300,.node []),(15166,.node [(16101,.node [])]),(15198,.node []),(15225,.node []),(15226,.node []),(15228,.node []),(15278,.node []),(15285,.node []),(15286,.node []),(15310,.node []),(15318,.node []),(15333,.node []),(15338,.node []),(15340,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(16101,.node []),(16217,.node []),(16220,.node []),(16241,.node []),(16277,.node []),(16325,.node []),(16332,.node []),(16337,.node []),(16340,.node []),(16353,.node [])]
theorem cert24_0103 : Common74.tested7 word24_0103 [11708, 3950, 6877, 16195, 3771, 1527, 13199, 12415] 66 tree24_0103 = true := by decide +kernel

def word24_0104 : List Nat := [3, 5, 24, 40, 74, 76, 81, 138, 148, 164, 193, 224, 51, 54]
def tree24_0104 : Cert := .node [(16357,.node [(14074,.node [(11551,.node [])])]),(16372,.node []),(8165,.node [(13306,.node []),(14014,.node []),(14074,.node []),(14266,.node [])]),(8180,.node []),(11695,.node [(14201,.node [(16116,.node [])]),(15345,.node []),(15346,.node []),(16116,.node []),(16241,.node []),(16368,.node [])]),(11757,.node [(14074,.node []),(15345,.node []),(15346,.node [])]),(12261,.node [(14074,.node [])]),(12276,.node []),(13305,.node []),(13306,.node [(15845,.node []),(16101,.node [])]),(13758,.node [(16101,.node []),(16217,.node []),(16241,.node []),(16353,.node [])]),(13820,.node []),(14014,.node [(15845,.node []),(15849,.node []),(16217,.node []),(16229,.node []),(16241,.node []),(16353,.node [])]),(14046,.node [(15345,.node []),(15849,.node []),(16181,.node []),(16229,.node []),(16241,.node []),(16353,.node [])]),(14074,.node [(14309,.node []),(15333,.node []),(15845,.node []),(15849,.node []),(15852,.node []),(16101,.node []),(16181,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(14076,.node [(15849,.node []),(16241,.node []),(16353,.node [])]),(14201,.node [(15790,.node [(16116,.node [])]),(15798,.node []),(16116,.node [])]),(14262,.node [(15737,.node []),(15849,.node [])]),(14266,.node [(15845,.node []),(16101,.node [])]),(14309,.node []),(14313,.node [(15678,.node []),(15798,.node []),(16116,.node [])]),(14324,.node []),(14328,.node [(16101,.node [])]),(15285,.node []),(15286,.node [(15737,.node []),(15849,.node [])]),(15318,.node [(15737,.node []),(15849,.node [])]),(15333,.node []),(15345,.node [(15678,.node []),(15740,.node []),(15790,.node []),(15852,.node [])]),(15346,.node [(15737,.node []),(15740,.node []),(15845,.node []),(15849,.node []),(15852,.node [])]),(15348,.node [(15737,.node []),(15849,.node [])]),(15678,.node [(16101,.node []),(16241,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]),(15737,.node [(15798,.node []),(16308,.node [])]),(15740,.node []),(15790,.node [(16101,.node []),(16116,.node []),(16217,.node []),(16241,.node []),(16353,.node []),(16368,.node [])]),(15798,.node [(15849,.node []),(16101,.node []),(16217,.node []),(16241,.node []),(16329,.node []),(16353,.node [])]),(15845,.node []),(15849,.node [(16308,.node [])]),(15852,.node []),(15860,.node []),(16101,.node []),(16116,.node []),(16181,.node []),(16217,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0104 : Common74.tested7 word24_0104 [11196, 3950, 7389, 16195, 3771, 1527, 13199, 12415] 66 tree24_0104 = true := by decide +kernel

def word24_0105 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 148, 161, 194, 224, 46, 53]
def tree24_0105 : Cert := .node [(15341,.node []),(16364,.node []),(7134,.node []),(7149,.node [(15858,.node [])]),(8110,.node [(15345,.node [])]),(8142,.node []),(8170,.node [(15285,.node [])]),(8172,.node []),(8178,.node [(13293,.node []),(14189,.node []),(14829,.node []),(15261,.node []),(15277,.node [])]),(11197,.node [(16114,.node [])]),(11245,.node []),(11257,.node []),(11260,.node []),(12268,.node []),(13293,.node [(15858,.node []),(16114,.node [])]),(14189,.node [(15858,.node []),(16114,.node [])]),(14253,.node [(16114,.node [])]),(14316,.node []),(14829,.node [(16114,.node [])]),(15085,.node [(15858,.node [])]),(15213,.node []),(15261,.node [(15858,.node []),(16106,.node []),(16114,.node [])]),(15277,.node [(15858,.node []),(16114,.node [])]),(15285,.node [(15850,.node []),(16106,.node []),(16108,.node [])]),(15309,.node []),(15321,.node []),(15324,.node []),(15333,.node []),(15337,.node []),(15340,.node []),(15345,.node []),(15348,.node []),(15725,.node []),(15789,.node []),(15850,.node []),(15852,.node []),(15858,.node []),(16106,.node []),(16108,.node []),(16114,.node []),(16236,.node []),(16244,.node []),(16300,.node []),(16332,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0105 : Common74.tested7 word24_0105 [7612, 11118, 3805, 12227, 7739, 1527, 13199, 12415] 66 tree24_0105 = true := by decide +kernel

def word24_0106 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 148, 162, 164, 193, 46, 113]
def tree24_0106 : Cert := .node [(12026,.node [(15797,.node [])]),(12153,.node [(15286,.node [])]),(15285,.node []),(15286,.node []),(15348,.node []),(15797,.node []),(15798,.node []),(15860,.node []),(16053,.node []),(16054,.node []),(16086,.node []),(16114,.node []),(16116,.node []),(16181,.node []),(16182,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_0106 : Common74.tested7 word24_0106 [6076, 11630, 10973, 12227, 7739, 2551, 6031, 12415] 66 tree24_0106 = true := by decide +kernel

def part24_003 : List (List Nat) := [word24_0077,word24_0078,word24_0079,word24_0080,word24_0081,word24_0082,word24_0083,word24_0084,word24_0085,word24_0086,word24_0087,word24_0088,word24_0089,word24_0090,word24_0091,word24_0092,word24_0093,word24_0094,word24_0095,word24_0096,word24_0097,word24_0098,word24_0099,word24_0100,word24_0101,word24_0102,word24_0103,word24_0104,word24_0105,word24_0106]
theorem done24_003 (U : List Nat) (h : U ∈ part24_003) : fastFinish U = false := by
  simp only [part24_003,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0077
  · exact Common74.sound _ _ _ _ cert24_0078
  · exact Common74.sound _ _ _ _ cert24_0079
  · exact Common74.sound _ _ _ _ cert24_0080
  · exact Common74.sound _ _ _ _ cert24_0081
  · exact Common74.sound _ _ _ _ cert24_0082
  · exact Common74.sound _ _ _ _ cert24_0083
  · exact Common74.sound _ _ _ _ cert24_0084
  · exact Common74.sound _ _ _ _ cert24_0085
  · exact Common74.sound _ _ _ _ cert24_0086
  · exact Common74.sound _ _ _ _ cert24_0087
  · exact Common74.sound _ _ _ _ cert24_0088
  · exact Common74.sound _ _ _ _ cert24_0089
  · exact Common74.sound _ _ _ _ cert24_0090
  · exact Common74.sound _ _ _ _ cert24_0091
  · exact Common74.sound _ _ _ _ cert24_0092
  · exact Common74.sound _ _ _ _ cert24_0093
  · exact Common74.sound _ _ _ _ cert24_0094
  · exact Common74.sound _ _ _ _ cert24_0095
  · exact Common74.sound _ _ _ _ cert24_0096
  · exact Common74.sound _ _ _ _ cert24_0097
  · exact Common74.sound _ _ _ _ cert24_0098
  · exact Common74.sound _ _ _ _ cert24_0099
  · exact Common74.sound _ _ _ _ cert24_0100
  · exact Common74.sound _ _ _ _ cert24_0101
  · exact Common74.sound _ _ _ _ cert24_0102
  · exact Common74.sound _ _ _ _ cert24_0103
  · exact Common74.sound _ _ _ _ cert24_0104
  · exact Common74.sound _ _ _ _ cert24_0105
  · exact Common74.sound _ _ _ _ cert24_0106
end Phase75
#print axioms Phase75.done24_003
