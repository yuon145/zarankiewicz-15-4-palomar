module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0197 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 30, 46, 225]
def tree24_0197 : Cert := .node [(12142,.node []),(12205,.node []),(12265,.node []),(12266,.node []),(15337,.node []),(15338,.node [(16293,.node [])]),(15849,.node [(16230,.node [])]),(15850,.node []),(16230,.node []),(16293,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_0197 : Common74.tested7 word24_0197 [7900, 9662, 9085, 10195, 13883, 2551, 7951, 6383] 66 tree24_0197 = true := by decide +kernel

def word24_0198 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 30, 102, 169]
def tree24_0198 : Cert := .node [(8046,.node []),(8109,.node []),(8169,.node []),(8170,.node []),(15338,.node [(16293,.node [])]),(15849,.node [(16230,.node [])]),(16230,.node []),(16293,.node []),(16353,.node []),(16354,.node []),(16360,.node [])]
theorem cert24_0198 : Common74.tested7 word24_0198 [7900, 9662, 9085, 6099, 13883, 2551, 12047, 6383] 66 tree24_0198 = true := by decide +kernel

def word24_0199 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 46, 51, 204]
def tree24_0199 : Cert := .node [(14190,.node [(16113,.node [])]),(14286,.node [(15097,.node [])]),(14314,.node []),(14316,.node []),(15097,.node [(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(15198,.node [(15849,.node [])]),(15214,.node [(16113,.node [])]),(15310,.node [(16113,.node [])]),(15338,.node [(16113,.node [])]),(15340,.node [(16113,.node [])]),(15352,.node []),(15726,.node [(16113,.node []),(16368,.node [])]),(15822,.node [(16113,.node []),(16368,.node [])]),(15849,.node [(16214,.node []),(16230,.node []),(16326,.node [])]),(15850,.node [(16113,.node [])]),(15852,.node [(16113,.node []),(16214,.node [])]),(16113,.node []),(16214,.node []),(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0199 : Common74.tested7 word24_0199 [11996, 9662, 4989, 6099, 11835, 8695, 7951, 6383] 66 tree24_0199 = true := by decide +kernel

def word24_0200 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 46, 78, 177]
def tree24_0200 : Cert := .node [(13950,.node [(15849,.node [])]),(14013,.node [(15338,.node [])]),(14073,.node []),(14074,.node []),(14328,.node []),(14974,.node []),(15037,.node []),(15097,.node []),(15098,.node []),(15226,.node []),(15338,.node [(16053,.node [])]),(15352,.node []),(15486,.node []),(15549,.node []),(15609,.node []),(15610,.node []),(15801,.node []),(15849,.node [(15990,.node [])]),(15864,.node []),(15990,.node []),(16053,.node []),(16113,.node []),(16114,.node []),(16368,.node [])]
theorem cert24_0200 : Common74.tested7 word24_0200 [7900, 9662, 9085, 10195, 7739, 4599, 12047, 6383] 66 tree24_0200 = true := by decide +kernel

def word24_0201 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 46, 99, 156]
def tree24_0201 : Cert := .node [(14074,.node [(15309,.node []),(16293,.node [])]),(14202,.node [(16293,.node [])]),(14314,.node []),(14328,.node []),(14974,.node [(16353,.node [])]),(15098,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15226,.node [(16293,.node [])]),(15309,.node [(15738,.node []),(16114,.node [])]),(15338,.node []),(15340,.node [(16114,.node [])]),(15352,.node []),(15610,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15738,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15850,.node [(16325,.node [])]),(15864,.node [(15990,.node []),(16325,.node [])]),(15990,.node []),(16114,.node []),(16242,.node []),(16293,.node []),(16325,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0201 : Common74.tested7 word24_0201 [11996, 9662, 4989, 6099, 7739, 8695, 12047, 6383] 66 tree24_0201 = true := by decide +kernel

def word24_0202 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 46, 113, 142]
def tree24_0202 : Cert := .node []
theorem cert24_0202 : Common74.tested7 word24_0202 [11996, 5566, 4989, 6099, 11835, 8695, 12047, 6383] 66 tree24_0202 = true := by decide +kernel

def word24_0203 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 46, 114, 141]
def tree24_0203 : Cert := .node [(14013,.node [(15338,.node [])]),(14237,.node [(15338,.node [])]),(14253,.node []),(14265,.node []),(14313,.node []),(15037,.node [(16354,.node [])]),(15261,.node [(16354,.node [])]),(15277,.node []),(15289,.node []),(15337,.node []),(15338,.node [(16053,.node []),(16277,.node [])]),(15549,.node [(16354,.node [])]),(15609,.node []),(15773,.node [(16354,.node [])]),(15789,.node []),(15801,.node []),(15849,.node []),(15864,.node []),(16053,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16325,.node []),(16353,.node []),(16354,.node []),(16356,.node [])]
theorem cert24_0203 : Common74.tested7 word24_0203 [7900, 9662, 4989, 6099, 11835, 8695, 12047, 6383] 66 tree24_0203 = true := by decide +kernel

def word24_0204 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 51, 108, 142]
def tree24_0204 : Cert := .node [(15097,.node [(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(15198,.node [(15849,.node [])]),(15352,.node []),(15849,.node [(15990,.node []),(16053,.node []),(16086,.node []),(16114,.node []),(16116,.node []),(16214,.node []),(16230,.node []),(16242,.node []),(16326,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]),(15990,.node []),(16053,.node []),(16085,.node []),(16086,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16214,.node []),(16230,.node []),(16242,.node []),(16326,.node []),(16340,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0204 : Common74.tested7 word24_0204 [14044, 5566, 2941, 4051, 13883, 8695, 12047, 6383] 66 tree24_0204 = true := by decide +kernel

def word24_0205 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 54, 78, 169]
def tree24_0205 : Cert := .node [(7806,.node []),(7869,.node []),(7929,.node []),(7930,.node []),(8030,.node []),(8046,.node []),(8058,.node []),(8093,.node []),(8109,.node []),(8121,.node []),(8169,.node []),(8170,.node []),(8184,.node []),(15338,.node [(16053,.node []),(16277,.node []),(16293,.node []),(16305,.node [])]),(15849,.node [(15990,.node []),(16214,.node []),(16230,.node []),(16242,.node [])]),(15990,.node []),(16053,.node []),(16113,.node []),(16114,.node []),(16214,.node []),(16230,.node []),(16242,.node []),(16277,.node []),(16293,.node []),(16305,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0205 : Common74.tested7 word24_0205 [7900, 9662, 9085, 4051, 13883, 4599, 12047, 6383] 66 tree24_0205 = true := by decide +kernel

def word24_0206 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 145, 162, 164, 54, 106, 141]
def tree24_0206 : Cert := .node [(8170,.node []),(11965,.node [(15338,.node [])]),(11997,.node []),(12025,.node []),(12028,.node []),(12189,.node [(15338,.node [])]),(12205,.node []),(12217,.node []),(12237,.node []),(12252,.node []),(12265,.node []),(12268,.node []),(12280,.node []),(15338,.node [(16053,.node []),(16277,.node [])]),(15773,.node [(16354,.node [])]),(15864,.node []),(16053,.node []),(16085,.node []),(16086,.node []),(16113,.node []),(16116,.node []),(16269,.node []),(16277,.node []),(16293,.node []),(16300,.node []),(16305,.node []),(16325,.node []),(16329,.node []),(16340,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0206 : Common74.tested7 word24_0206 [7900, 9662, 4989, 4051, 13883, 8695, 12047, 6383] 66 tree24_0206 = true := by decide +kernel

def word24_0207 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 51, 102, 180]
def tree24_0207 : Cert := .node [(16361,.node []),(8169,.node []),(8172,.node []),(12265,.node [(15334,.node []),(15582,.node []),(16338,.node [])]),(14313,.node []),(15334,.node [(16233,.node []),(16248,.node [])]),(15337,.node []),(15582,.node [(16233,.node []),(16297,.node [])]),(15723,.node []),(15726,.node []),(15738,.node []),(15774,.node [(16105,.node []),(16353,.node [])]),(15822,.node []),(15834,.node []),(15846,.node [(16297,.node [])]),(15849,.node []),(15852,.node []),(15858,.node [(16297,.node [])]),(15864,.node []),(15979,.node [(16356,.node []),(16368,.node [])]),(16105,.node []),(16218,.node [(16353,.node []),(16356,.node [])]),(16233,.node [(16338,.node [])]),(16234,.node []),(16248,.node []),(16297,.node []),(16329,.node []),(16330,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0207 : Common74.tested7 word24_0207 [13276, 9918, 3453, 15571, 5051, 1911, 12047, 6383] 66 tree24_0207 = true := by decide +kernel

def word24_0208 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 51, 116, 166]
def tree24_0208 : Cert := .node [(8169,.node []),(14811,.node []),(15063,.node []),(15334,.node []),(15723,.node []),(15726,.node []),(15738,.node []),(15771,.node [(16356,.node [])]),(15819,.node []),(15834,.node []),(15843,.node []),(15846,.node []),(15849,.node []),(15858,.node []),(15864,.node []),(15979,.node [(16356,.node []),(16368,.node [])]),(16075,.node []),(16099,.node []),(16105,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0208 : Common74.tested7 word24_0208 [13276, 5822, 3453, 15571, 9147, 1911, 12047, 6383] 66 tree24_0208 = true := by decide +kernel

def word24_0209 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 53, 54, 226]
def tree24_0209 : Cert := .node [(16361,.node []),(16364,.node []),(8169,.node []),(8172,.node []),(12265,.node []),(12268,.node []),(14313,.node []),(14316,.node []),(15277,.node [(15858,.node [])]),(15309,.node []),(15334,.node [(16233,.node [])]),(15337,.node []),(15340,.node []),(15846,.node [(16297,.node [])]),(15849,.node []),(15852,.node []),(15858,.node [(16045,.node []),(16297,.node []),(16300,.node [])]),(16045,.node [(16338,.node []),(16354,.node []),(16368,.node [])]),(16077,.node []),(16105,.node []),(16108,.node []),(16233,.node [(16338,.node [])]),(16234,.node []),(16236,.node [(16338,.node [])]),(16297,.node []),(16300,.node []),(16329,.node []),(16330,.node []),(16332,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0209 : Common74.tested7 word24_0209 [13276, 3774, 9597, 15571, 9147, 1911, 7951, 6383] 66 tree24_0209 = true := by decide +kernel

def word24_0210 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 53, 102, 178]
def tree24_0210 : Cert := .node [(16361,.node []),(8169,.node []),(8172,.node []),(12265,.node [(15334,.node []),(16338,.node [])]),(14313,.node []),(15334,.node [(16233,.node []),(16248,.node [])]),(15337,.node []),(15723,.node [(16108,.node [])]),(15738,.node [(16045,.node []),(16077,.node []),(16105,.node []),(16108,.node [])]),(15834,.node [(16045,.node [])]),(15846,.node [(16297,.node [])]),(15849,.node []),(15858,.node [(16045,.node []),(16297,.node [])]),(15864,.node [(15979,.node [])]),(15979,.node [(16356,.node []),(16368,.node [])]),(16045,.node [(16338,.node []),(16354,.node []),(16368,.node [])]),(16077,.node []),(16105,.node []),(16108,.node []),(16218,.node [(16353,.node []),(16356,.node [])]),(16233,.node [(16338,.node [])]),(16234,.node []),(16248,.node []),(16297,.node []),(16329,.node []),(16330,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0210 : Common74.tested7 word24_0210 [13276, 3774, 9597, 15571, 5051, 1911, 12047, 6383] 66 tree24_0210 = true := by decide +kernel

def word24_0211 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 53, 114, 166]
def tree24_0211 : Cert := .node [(8169,.node []),(14811,.node []),(15063,.node []),(15334,.node []),(15723,.node []),(15738,.node [(16045,.node [])]),(15771,.node [(16356,.node [])]),(15819,.node []),(15834,.node [(16045,.node [])]),(15843,.node []),(15846,.node []),(15849,.node []),(15858,.node [(16045,.node [])]),(15864,.node []),(15979,.node [(16356,.node []),(16368,.node [])]),(16045,.node [(16338,.node []),(16354,.node []),(16368,.node [])]),(16075,.node []),(16099,.node []),(16105,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0211 : Common74.tested7 word24_0211 [13276, 3774, 5501, 15571, 9147, 1911, 12047, 6383] 66 tree24_0211 = true := by decide +kernel

def word24_0212 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 54, 54, 225]
def tree24_0212 : Cert := .node [(12265,.node []),(12268,.node []),(14313,.node []),(14316,.node []),(16218,.node []),(16233,.node []),(16234,.node []),(16297,.node [])]
theorem cert24_0212 : Common74.tested7 word24_0212 [7132, 9918, 9597, 15571, 9147, 1911, 7951, 6383] 66 tree24_0212 = true := by decide +kernel

def word24_0213 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 54, 99, 180]
def tree24_0213 : Cert := .node [(8172,.node []),(12265,.node []),(15334,.node []),(15582,.node []),(15726,.node []),(15738,.node []),(15774,.node [(16353,.node [])]),(15822,.node []),(15834,.node []),(15846,.node []),(15852,.node []),(15858,.node []),(15864,.node []),(16218,.node []),(16234,.node []),(16248,.node []),(16329,.node []),(16330,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0213 : Common74.tested7 word24_0213 [11228, 9918, 5501, 15571, 5051, 1911, 12047, 6383] 66 tree24_0213 = true := by decide +kernel

def word24_0214 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 54, 102, 177]
def tree24_0214 : Cert := .node [(12265,.node [(14943,.node [])]),(14313,.node [(14943,.node [])]),(14943,.node [(16297,.node [])]),(15214,.node []),(15277,.node [(15738,.node [])]),(15723,.node []),(15738,.node []),(15979,.node []),(16218,.node []),(16233,.node []),(16234,.node []),(16248,.node []),(16297,.node [])]
theorem cert24_0214 : Common74.tested7 word24_0214 [7132, 9918, 9597, 15571, 5051, 1911, 12047, 6383] 66 tree24_0214 = true := by decide +kernel

def word24_0215 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 54, 113, 166]
def tree24_0215 : Cert := .node [(8169,.node [(15774,.node [])]),(14559,.node []),(14751,.node []),(14799,.node []),(14811,.node []),(14943,.node []),(15055,.node []),(15063,.node []),(15334,.node []),(15519,.node [(16356,.node [])]),(15567,.node []),(15582,.node []),(15723,.node []),(15738,.node [(16077,.node [])]),(15771,.node [(16356,.node [])]),(15774,.node [(16105,.node []),(16353,.node [])]),(15819,.node []),(15822,.node []),(15834,.node []),(15843,.node []),(15846,.node []),(15849,.node []),(15858,.node []),(15864,.node []),(15979,.node [(16356,.node []),(16368,.node [])]),(16075,.node []),(16077,.node []),(16099,.node []),(16105,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0215 : Common74.tested7 word24_0215 [11228, 5822, 5501, 15571, 9147, 1911, 12047, 6383] 66 tree24_0215 = true := by decide +kernel

def word24_0216 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 54, 114, 165]
def tree24_0216 : Cert := .node [(12265,.node []),(12268,.node []),(14313,.node []),(15277,.node [(15738,.node [])]),(15723,.node [(16300,.node [])]),(15738,.node [(16045,.node []),(16297,.node []),(16300,.node [])]),(16045,.node []),(16233,.node []),(16248,.node []),(16297,.node []),(16300,.node [])]
theorem cert24_0216 : Common74.tested7 word24_0216 [7132, 9918, 5501, 15571, 9147, 1911, 12047, 6383] 66 tree24_0216 = true := by decide +kernel

def word24_0217 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 54, 116, 163]
def tree24_0217 : Cert := .node [(12268,.node [(15979,.node [])]),(14943,.node []),(15214,.node []),(15726,.node []),(15738,.node []),(15979,.node []),(16218,.node []),(16234,.node []),(16236,.node []),(16248,.node [])]
theorem cert24_0217 : Common74.tested7 word24_0217 [7132, 5822, 9597, 15571, 9147, 1911, 12047, 6383] 66 tree24_0217 = true := by decide +kernel

def word24_0218 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 161, 54, 54]
def tree24_0218 : Cert := .node []
theorem cert24_0218 : Common74.tested7 word24_0218 [13276, 3774, 3453, 15571, 3003, 1911, 16143, 12527] 65 tree24_0218 = true := by decide +kernel

def word24_0219 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 161, 54, 86]
def tree24_0219 : Cert := .node []
theorem cert24_0219 : Common74.tested7 word24_0219 [13276, 3774, 3453, 15571, 3003, 10103, 7951, 12527] 65 tree24_0219 = true := by decide +kernel

def word24_0220 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 140, 145, 161, 54, 118]
def tree24_0220 : Cert := .node []
theorem cert24_0220 : Common74.tested7 word24_0220 [13276, 3774, 3453, 15571, 3003, 1911, 7951, 12527] 66 tree24_0220 = true := by decide +kernel

def word24_0221 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 148, 161, 30, 53, 226]
def tree24_0221 : Cert := .node [(7131,.node [(14316,.node [])]),(7901,.node [(12259,.node [])]),(12259,.node [(15037,.node [])]),(14316,.node [(14971,.node [])]),(14971,.node [(15852,.node []),(16108,.node []),(16360,.node [])]),(15037,.node [(15331,.node []),(15843,.node []),(16353,.node [])]),(15067,.node []),(15069,.node []),(15091,.node [(15852,.node []),(16045,.node [])]),(15094,.node []),(15097,.node [(15846,.node [])]),(15100,.node [(15211,.node []),(15843,.node [])]),(15211,.node [(16092,.node []),(16108,.node []),(16116,.node [])]),(15307,.node []),(15315,.node [(15852,.node []),(16045,.node [])]),(15331,.node [(15852,.node []),(16045,.node [])]),(15337,.node [(15846,.node [])]),(15346,.node [(15852,.node []),(16045,.node [])]),(15843,.node [(16092,.node []),(16108,.node []),(16116,.node [])]),(15846,.node [(16105,.node [])]),(15852,.node []),(16045,.node []),(16077,.node []),(16092,.node []),(16105,.node []),(16108,.node []),(16116,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0221 : Common74.tested7 word24_0221 [11228, 5822, 9597, 14035, 9659, 2935, 7951, 6383] 66 tree24_0221 = true := by decide +kernel

def word24_0222 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 148, 161, 30, 99, 180]
def tree24_0222 : Cert := .node [(15195,.node [(15846,.node [])]),(15226,.node []),(15726,.node []),(15822,.node [(16353,.node [])]),(15846,.node []),(15852,.node []),(16353,.node []),(16360,.node [])]
theorem cert24_0222 : Common74.tested7 word24_0222 [11228, 9918, 5501, 14035, 5563, 2935, 12047, 6383] 66 tree24_0222 = true := by decide +kernel

def word24_0223 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 148, 161, 30, 102, 177]
def tree24_0223 : Cert := .node [(7901,.node []),(11227,.node [(15846,.node [])]),(14971,.node [(16053,.node [])]),(14974,.node [(16353,.node [])]),(15037,.node [(15195,.node [])]),(15069,.node []),(15070,.node []),(15094,.node []),(15097,.node []),(15100,.node []),(15195,.node [(15846,.node []),(16053,.node [])]),(15211,.node [(16053,.node []),(16085,.node []),(16116,.node [])]),(15226,.node [(16053,.node [])]),(15321,.node []),(15322,.node []),(15337,.node []),(15346,.node []),(15352,.node []),(15846,.node []),(16053,.node []),(16085,.node []),(16089,.node []),(16105,.node []),(16113,.node []),(16116,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0223 : Common74.tested7 word24_0223 [7132, 9918, 9597, 14035, 5563, 2935, 12047, 6383] 66 tree24_0223 = true := by decide +kernel

def word24_0224 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 148, 161, 30, 113, 166]
def tree24_0224 : Cert := .node [(15323,.node []),(16093,.node []),(7131,.node []),(7901,.node [(16234,.node [])]),(8163,.node [(11997,.node [])]),(11227,.node [(15846,.node [])]),(11997,.node []),(13023,.node [(16234,.node [])]),(13215,.node [(16105,.node []),(16353,.node [])]),(13263,.node [(15990,.node []),(16053,.node []),(16242,.node [])]),(13275,.node []),(14045,.node [(15846,.node []),(16234,.node [])]),(14286,.node [(14971,.node [])]),(14310,.node [(14971,.node []),(15195,.node []),(15211,.node []),(15226,.node [(15581,.node [])]),(15581,.node []),(15965,.node [])]),(14811,.node [(15966,.node []),(15990,.node [])]),(14971,.node [(15822,.node [(16053,.node [])]),(16053,.node [])]),(15067,.node []),(15069,.node []),(15070,.node []),(15091,.node []),(15094,.node []),(15097,.node [(15846,.node [])]),(15195,.node [(15846,.node []),(16053,.node []),(16102,.node [])]),(15211,.node [(16053,.node []),(16085,.node []),(16116,.node [])]),(15226,.node [(15581,.node []),(16053,.node [])]),(15259,.node [(15846,.node [])]),(15307,.node [(15990,.node []),(16053,.node [])]),(15315,.node []),(15321,.node [(15846,.node [])]),(15322,.node []),(15331,.node [(15965,.node []),(15966,.node []),(16029,.node []),(16053,.node [])]),(15337,.node [(15846,.node []),(15990,.node []),(16053,.node [])]),(15346,.node []),(15352,.node [(15846,.node [])]),(15581,.node [(16234,.node []),(16354,.node [])]),(15822,.node [(16053,.node []),(16113,.node []),(16337,.node []),(16353,.node []),(16368,.node [])]),(15846,.node [(15965,.node []),(16029,.node []),(16089,.node []),(16105,.node []),(16113,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16360,.node []),(16368,.node [])]),(15965,.node [(16354,.node [])]),(15966,.node [(16353,.node [])]),(15990,.node [(16105,.node []),(16353,.node []),(16360,.node [])]),(16029,.node []),(16053,.node [(16234,.node [])]),(16077,.node [(16242,.node [])]),(16078,.node []),(16085,.node [(16234,.node [])]),(16089,.node []),(16092,.node []),(16102,.node []),(16105,.node [(16242,.node [])]),(16113,.node [(16234,.node [])]),(16116,.node [(16234,.node [])]),(16218,.node []),(16234,.node []),(16242,.node []),(16330,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0224 : Common74.tested7 word24_0224 [11228, 5822, 5501, 14035, 9659, 2935, 12047, 6383] 66 tree24_0224 = true := by decide +kernel

def word24_0225 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 148, 161, 46, 54, 209]
def tree24_0225 : Cert := .node [(16295,.node []),(16327,.node []),(16355,.node []),(16358,.node []),(8103,.node []),(8135,.node []),(8163,.node [(12268,.node [])]),(8166,.node []),(12142,.node []),(12199,.node [(15352,.node [])]),(12231,.node [(15352,.node [])]),(12238,.node []),(12259,.node []),(12262,.node []),(12268,.node []),(13263,.node []),(14031,.node []),(14190,.node []),(14247,.node [(15352,.node [])]),(14279,.node []),(14286,.node []),(14307,.node []),(14310,.node []),(14316,.node []),(15271,.node []),(15303,.node []),(15331,.node []),(15334,.node []),(15337,.node []),(15352,.node [(15783,.node []),(16039,.node [])]),(15783,.node [(16344,.node []),(16360,.node []),(16368,.node [])]),(15815,.node []),(15843,.node []),(15846,.node []),(16039,.node []),(16071,.node []),(16099,.node []),(16102,.node []),(16105,.node [(16230,.node [])]),(16167,.node []),(16199,.node []),(16227,.node []),(16230,.node []),(16234,.node []),(16263,.node []),(16277,.node []),(16291,.node []),(16293,.node []),(16294,.node []),(16323,.node []),(16325,.node []),(16326,.node []),(16330,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0225 : Common74.tested7 word24_0225 [7132, 9918, 9597, 14035, 3515, 9079, 7951, 6383] 66 tree24_0225 = true := by decide +kernel

def word24_0226 : List Nat := [3, 5, 24, 40, 192, 73, 82, 100, 138, 148, 161, 46, 85, 178]
def tree24_0226 : Cert := .node [(16093,.node []),(7901,.node [(12199,.node []),(12259,.node []),(16234,.node [])]),(8142,.node []),(8172,.node [(12259,.node [])]),(11997,.node []),(12199,.node []),(12231,.node []),(12259,.node []),(12262,.node []),(14045,.node [(16234,.node [])]),(15037,.node [(16354,.node [])]),(15069,.node [(16291,.node [])]),(15097,.node [(16263,.node [])]),(15100,.node [(16291,.node [])]),(15321,.node []),(15337,.node []),(15352,.node []),(15581,.node [(16234,.node []),(16291,.node []),(16354,.node [])]),(15965,.node [(16354,.node [])]),(16029,.node []),(16045,.node []),(16053,.node [(16234,.node [])]),(16077,.node []),(16078,.node []),(16085,.node [(16234,.node [])]),(16089,.node []),(16092,.node []),(16105,.node []),(16108,.node []),(16113,.node [(16234,.node [])]),(16116,.node [(16234,.node [])]),(16234,.node []),(16263,.node []),(16277,.node []),(16291,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16326,.node []),(16330,.node []),(16337,.node []),(16344,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0226 : Common74.tested7 word24_0226 [11228, 5822, 9597, 14035, 3515, 4983, 12047, 6383] 66 tree24_0226 = true := by decide +kernel

def part24_007 : List (List Nat) := [word24_0197,word24_0198,word24_0199,word24_0200,word24_0201,word24_0202,word24_0203,word24_0204,word24_0205,word24_0206,word24_0207,word24_0208,word24_0209,word24_0210,word24_0211,word24_0212,word24_0213,word24_0214,word24_0215,word24_0216,word24_0217,word24_0218,word24_0219,word24_0220,word24_0221,word24_0222,word24_0223,word24_0224,word24_0225,word24_0226]
theorem done24_007 (U : List Nat) (h : U ∈ part24_007) : fastFinish U = false := by
  simp only [part24_007,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0197
  · exact Common74.sound _ _ _ _ cert24_0198
  · exact Common74.sound _ _ _ _ cert24_0199
  · exact Common74.sound _ _ _ _ cert24_0200
  · exact Common74.sound _ _ _ _ cert24_0201
  · exact Common74.sound _ _ _ _ cert24_0202
  · exact Common74.sound _ _ _ _ cert24_0203
  · exact Common74.sound _ _ _ _ cert24_0204
  · exact Common74.sound _ _ _ _ cert24_0205
  · exact Common74.sound _ _ _ _ cert24_0206
  · exact Common74.sound _ _ _ _ cert24_0207
  · exact Common74.sound _ _ _ _ cert24_0208
  · exact Common74.sound _ _ _ _ cert24_0209
  · exact Common74.sound _ _ _ _ cert24_0210
  · exact Common74.sound _ _ _ _ cert24_0211
  · exact Common74.sound _ _ _ _ cert24_0212
  · exact Common74.sound _ _ _ _ cert24_0213
  · exact Common74.sound _ _ _ _ cert24_0214
  · exact Common74.sound _ _ _ _ cert24_0215
  · exact Common74.sound _ _ _ _ cert24_0216
  · exact Common74.sound _ _ _ _ cert24_0217
  · exact Common74.sound _ _ _ _ cert24_0218
  · exact Common74.sound _ _ _ _ cert24_0219
  · exact Common74.sound _ _ _ _ cert24_0220
  · exact Common74.sound _ _ _ _ cert24_0221
  · exact Common74.sound _ _ _ _ cert24_0222
  · exact Common74.sound _ _ _ _ cert24_0223
  · exact Common74.sound _ _ _ _ cert24_0224
  · exact Common74.sound _ _ _ _ cert24_0225
  · exact Common74.sound _ _ _ _ cert24_0226
end Phase75
#print axioms Phase75.done24_007
