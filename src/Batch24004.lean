module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0107 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 148, 162, 164, 193, 54, 105]
def tree24_0107 : Cert := .node []
theorem cert24_0107 : Common74.tested7 word24_0107 [6076, 11630, 10973, 8131, 11835, 2551, 6031, 12415] 66 tree24_0107 = true := by decide +kernel

def word24_0108 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 148, 162, 164, 194, 53, 105]
def tree24_0108 : Cert := .node [(15346,.node []),(15864,.node []),(16114,.node []),(16181,.node []),(16229,.node []),(16233,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_0108 : Common74.tested7 word24_0108 [4028, 13678, 10973, 8131, 11835, 2551, 6031, 12415] 66 tree24_0108 = true := by decide +kernel

def word24_0109 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 148, 162, 164, 200, 51, 101]
def tree24_0109 : Cert := .node [(13817,.node [(16114,.node [])]),(14201,.node [(15346,.node [])]),(14841,.node [(16214,.node [])]),(15346,.node []),(15579,.node []),(15707,.node []),(15833,.node []),(15834,.node []),(15857,.node []),(15858,.node []),(16114,.node []),(16214,.node []),(16241,.node []),(16242,.node [])]
theorem cert24_0109 : Common74.tested7 word24_0109 [4028, 11630, 6877, 14275, 11835, 2551, 6031, 12415] 66 tree24_0109 = true := by decide +kernel

def word24_0110 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 148, 162, 193, 224, 46, 53]
def tree24_0110 : Cert := .node [(16310,.node []),(16372,.node []),(8118,.node []),(8180,.node []),(11709,.node [(16114,.node [])]),(11772,.node []),(12214,.node []),(12276,.node []),(14189,.node [(15346,.node []),(16054,.node []),(16086,.node []),(16114,.node []),(16306,.node [])]),(14261,.node [(16106,.node [])]),(14262,.node []),(14324,.node []),(14829,.node [(16054,.node []),(16086,.node []),(16114,.node []),(16306,.node [])]),(15213,.node [(16086,.node [])]),(15285,.node []),(15286,.node []),(15318,.node []),(15333,.node []),(15337,.node [(15798,.node [])]),(15338,.node [(15797,.node [])]),(15345,.node []),(15346,.node [(15773,.node []),(15789,.node [])]),(15348,.node []),(15725,.node [(16054,.node [])]),(15773,.node [(16106,.node []),(16114,.node [])]),(15789,.node [(16054,.node []),(16086,.node []),(16114,.node []),(16116,.node [])]),(15797,.node [(16106,.node [])]),(15798,.node []),(15836,.node []),(15852,.node [(16054,.node [])]),(15860,.node []),(16054,.node []),(16086,.node []),(16106,.node []),(16114,.node []),(16116,.node []),(16182,.node []),(16236,.node []),(16244,.node []),(16278,.node []),(16294,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16340,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0110 : Common74.tested7 word24_0110 [7100, 11630, 3805, 12227, 7739, 1527, 13199, 12415] 66 tree24_0110 = true := by decide +kernel

def word24_0111 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 162, 164, 193, 200, 53, 54]
def tree24_0111 : Cert := .node [(6138,.node []),(13818,.node []),(14013,.node []),(14074,.node []),(14076,.node []),(14141,.node [(16090,.node [])]),(14189,.node []),(14201,.node []),(14202,.node []),(14204,.node []),(16090,.node [])]
theorem cert24_0111 : Common74.tested7 word24_0111 [11196, 7790, 3549, 14275, 3899, 3319, 13199, 12415] 66 tree24_0111 = true := by decide +kernel

def word24_0112 : List Nat := [3, 5, 24, 40, 74, 76, 81, 146, 162, 164, 193, 224, 30, 53]
def tree24_0112 : Cert := .node [(14330,.node []),(6138,.node []),(10234,.node [(16029,.node [])]),(12276,.node []),(13305,.node [(15830,.node [])]),(13306,.node []),(13818,.node [(15333,.node []),(16029,.node [])]),(14074,.node [(15333,.node [])]),(14189,.node [(15346,.node []),(15830,.node []),(15858,.node [])]),(14201,.node [(15318,.node []),(15830,.node [])]),(14202,.node [(15333,.node []),(16029,.node [])]),(14265,.node [(15830,.node [])]),(14266,.node []),(14294,.node []),(14298,.node []),(14314,.node []),(14322,.node [(16029,.node [])]),(14328,.node []),(14827,.node [(16092,.node [])]),(15067,.node []),(15318,.node []),(15333,.node [(15610,.node [])]),(15345,.node []),(15346,.node [(16029,.node [])]),(15610,.node []),(15830,.node []),(15850,.node [(16029,.node [])]),(15858,.node [(16029,.node [])]),(16029,.node []),(16092,.node []),(16340,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0112 : Common74.tested7 word24_0112 [7100, 11886, 3549, 12227, 3899, 5367, 13199, 12415] 66 tree24_0112 = true := by decide +kernel

def word24_0113 : List Nat := [3, 5, 24, 40, 74, 81, 100, 140, 146, 161, 193, 200, 54, 54]
def tree24_0113 : Cert := .node [(5599,.node [(15345,.node []),(15346,.node []),(16368,.node [])]),(5630,.node [(11251,.node []),(15345,.node [])]),(6109,.node [(11251,.node []),(15346,.node [])]),(6140,.node [(7155,.node []),(11131,.node []),(11239,.node []),(11251,.node []),(15345,.node []),(15346,.node [])]),(7023,.node [(14324,.node []),(14328,.node []),(16368,.node [])]),(7035,.node [(10236,.node []),(14324,.node [])]),(7143,.node [(10236,.node []),(14328,.node [])]),(7155,.node [(9726,.node []),(10205,.node []),(10236,.node []),(14324,.node []),(14328,.node [])]),(9695,.node [(15345,.node []),(15346,.node []),(16368,.node [])]),(9726,.node [(15345,.node [])]),(10205,.node [(15346,.node [])]),(10236,.node [(11251,.node []),(15345,.node []),(15346,.node [])]),(11119,.node [(14324,.node []),(14328,.node []),(16368,.node [])]),(11131,.node [(14324,.node [])]),(11239,.node [(14328,.node [])]),(11251,.node [(14324,.node []),(14328,.node [])]),(13302,.node []),(13305,.node []),(13814,.node []),(13818,.node []),(14073,.node [(14262,.node [])]),(14262,.node []),(14293,.node []),(14297,.node []),(14324,.node []),(14328,.node []),(15094,.node [(15289,.node [])]),(15225,.node []),(15226,.node []),(15289,.node []),(15333,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15738,.node []),(16325,.node []),(16368,.node [])]
theorem cert24_0113 : Common74.tested7 word24_0113 [14812, 3822, 3901, 14179, 3803, 3511, 13199, 12415] 66 tree24_0113 = true := by decide +kernel

def word24_0114 : List Nat := [3, 5, 24, 40, 74, 81, 100, 140, 146, 161, 194, 224, 30, 53]
def tree24_0114 : Cert := .node [(13305,.node [(16054,.node [])]),(13787,.node [(16236,.node [])]),(14045,.node [(15283,.node []),(15345,.node [])]),(14061,.node [(15283,.node []),(15827,.node []),(16306,.node [])]),(14073,.node []),(14076,.node [(14779,.node []),(15163,.node []),(15283,.node [])]),(14171,.node [(16054,.node []),(16116,.node []),(16236,.node [])]),(14291,.node [(15228,.node []),(16236,.node [])]),(14297,.node [(16236,.node [])]),(14328,.node [(15163,.node [])]),(14779,.node [(16116,.node []),(16236,.node [])]),(15163,.node []),(15197,.node [(15827,.node []),(16054,.node []),(16306,.node [])]),(15213,.node [(15827,.node [])]),(15225,.node [(15827,.node [])]),(15228,.node [(15827,.node [])]),(15283,.node []),(15289,.node []),(15345,.node []),(15827,.node []),(16054,.node []),(16116,.node []),(16236,.node []),(16306,.node []),(16368,.node [])]
theorem cert24_0114 : Common74.tested7 word24_0114 [7644, 10990, 3901, 12131, 3803, 5559, 13199, 12415] 66 tree24_0114 = true := by decide +kernel

def word24_0115 : List Nat := [3, 5, 24, 40, 74, 81, 100, 140, 146, 162, 193, 200, 53, 54]
def tree24_0115 : Cert := .node [(6103,.node []),(6107,.node []),(9211,.node []),(9695,.node [(15345,.node []),(16368,.node [])]),(9726,.node [(15345,.node [])]),(9951,.node []),(9967,.node [(16368,.node [])]),(9979,.node []),(9982,.node []),(10199,.node []),(10203,.node []),(10230,.node []),(10234,.node []),(11239,.node []),(11251,.node [(13789,.node []),(13820,.node [])]),(13305,.node []),(13789,.node [(16368,.node [])]),(13820,.node []),(14045,.node []),(14061,.node []),(14073,.node [(14262,.node [])]),(14076,.node []),(14262,.node []),(14266,.node []),(14293,.node []),(14294,.node []),(14297,.node []),(14298,.node []),(14324,.node []),(14328,.node []),(15333,.node []),(15345,.node []),(16325,.node []),(16368,.node [])]
theorem cert24_0115 : Common74.tested7 word24_0115 [11228, 7406, 3901, 14179, 3803, 3511, 13199, 12415] 66 tree24_0115 = true := by decide +kernel

def word24_0116 : List Nat := [3, 5, 24, 40, 74, 81, 100, 140, 146, 162, 193, 224, 30, 53]
def tree24_0116 : Cert := .node [(14299,.node [(16244,.node [])]),(5115,.node [(12214,.node []),(16244,.node [])]),(5883,.node [(16244,.node [])]),(5886,.node []),(6107,.node [(16182,.node []),(16244,.node [])]),(6138,.node []),(7155,.node [(14061,.node []),(15709,.node []),(15740,.node [])]),(10199,.node []),(10203,.node [(15740,.node []),(16244,.node [])]),(11223,.node [(14061,.node [(15802,.node [])]),(15802,.node [])]),(12214,.node [(13305,.node []),(14045,.node []),(14073,.node []),(14297,.node [])]),(12276,.node [(13243,.node []),(13787,.node []),(14011,.node []),(14171,.node []),(14235,.node []),(14283,.node []),(14779,.node []),(15771,.node [])]),(13243,.node [(15740,.node []),(16116,.node []),(16244,.node [])]),(13275,.node [(16054,.node []),(16244,.node [])]),(13305,.node [(16054,.node []),(16182,.node []),(16244,.node [])]),(13787,.node [(16116,.node []),(16182,.node []),(16244,.node [])]),(14011,.node [(15740,.node []),(16116,.node []),(16244,.node []),(16368,.node [])]),(14043,.node [(16182,.node []),(16244,.node [])]),(14045,.node [(15283,.node []),(15802,.node []),(16182,.node []),(16306,.node [])]),(14061,.node [(15283,.node []),(15315,.node []),(15802,.node []),(16182,.node []),(16306,.node [])]),(14073,.node [(15802,.node []),(16054,.node []),(16182,.node []),(16306,.node [])]),(14076,.node [(14779,.node []),(15283,.node []),(15547,.node []),(15771,.node []),(15802,.node []),(16306,.node [])]),(14171,.node [(16054,.node []),(16116,.node []),(16244,.node []),(16368,.node [])]),(14235,.node [(15740,.node []),(16116,.node []),(16244,.node [])]),(14266,.node [(15709,.node []),(16116,.node [])]),(14283,.node [(15740,.node []),(16054,.node []),(16116,.node []),(16244,.node [])]),(14291,.node [(15740,.node []),(16244,.node [])]),(14297,.node [(16054,.node []),(16182,.node []),(16244,.node [])]),(14298,.node [(16244,.node [])]),(14328,.node [(15547,.node []),(16054,.node [])]),(14779,.node [(16116,.node []),(16244,.node [])]),(15275,.node [(15740,.node []),(16116,.node [])]),(15283,.node [(15709,.node []),(15740,.node [])]),(15315,.node [(15709,.node []),(15740,.node [])]),(15345,.node [(15709,.node [])]),(15547,.node []),(15709,.node [(16054,.node []),(16298,.node []),(16306,.node [])]),(15740,.node []),(15771,.node [(16116,.node []),(16244,.node [])]),(15802,.node []),(16054,.node []),(16116,.node []),(16182,.node []),(16244,.node []),(16298,.node []),(16306,.node []),(16368,.node [])]
theorem cert24_0116 : Common74.tested7 word24_0116 [7132, 11502, 3901, 12131, 3803, 5559, 13199, 12415] 66 tree24_0116 = true := by decide +kernel

def word24_0117 : List Nat := [3, 5, 24, 40, 74, 81, 100, 146, 148, 162, 164, 193, 30, 105]
def tree24_0117 : Cert := .node [(8057,.node [(15094,.node []),(16054,.node [])]),(14070,.node [(15352,.node []),(15864,.node []),(16233,.node [])]),(14198,.node [(15352,.node [])]),(15094,.node [(16233,.node [])]),(15352,.node []),(15864,.node []),(16054,.node [(16233,.node [])]),(16058,.node [(16229,.node [])]),(16085,.node []),(16116,.node []),(16120,.node []),(16213,.node []),(16229,.node []),(16233,.node []),(16241,.node []),(16244,.node []),(16248,.node [])]
theorem cert24_0117 : Common74.tested7 word24_0117 [6108, 11630, 10941, 4067, 11867, 6583, 6031, 12415] 66 tree24_0117 = true := by decide +kernel

def word24_0118 : List Nat := [3, 5, 24, 40, 74, 81, 100, 146, 148, 162, 193, 200, 46, 53]
def tree24_0118 : Cert := .node [(14039,.node [(16360,.node [])]),(14167,.node []),(14189,.node []),(14293,.node []),(14294,.node []),(14324,.node []),(14829,.node [(16338,.node [])]),(15191,.node []),(15213,.node []),(15333,.node []),(15337,.node []),(15345,.node []),(15821,.node []),(16071,.node []),(16199,.node []),(16205,.node []),(16214,.node []),(16233,.node []),(16325,.node []),(16326,.node []),(16329,.node []),(16330,.node []),(16338,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0118 : Common74.tested7 word24_0118 [7132, 11630, 3773, 10211, 7771, 3511, 13199, 12415] 66 tree24_0118 = true := by decide +kernel

def word24_0119 : List Nat := [3, 5, 24, 40, 74, 81, 100, 146, 148, 164, 193, 200, 46, 51]
def tree24_0119 : Cert := .node [(13302,.node []),(14014,.node [(15219,.node []),(15345,.node [])]),(14293,.node [(16058,.node [])]),(14324,.node []),(14830,.node [(15345,.node []),(16368,.node [])]),(15079,.node [(16312,.node [])]),(15091,.node [(15822,.node [])]),(15191,.node []),(15207,.node [(16058,.node []),(16312,.node [])]),(15219,.node [(15822,.node [])]),(15222,.node []),(15289,.node []),(15290,.node []),(15333,.node [(16058,.node [])]),(15334,.node []),(15345,.node [(15822,.node [])]),(15346,.node []),(15822,.node [(16368,.node [])]),(16058,.node [(16325,.node [])]),(16282,.node []),(16312,.node []),(16325,.node []),(16368,.node [])]
theorem cert24_0119 : Common74.tested7 word24_0119 [7132, 3950, 11453, 10211, 7771, 3511, 13199, 12415] 66 tree24_0119 = true := by decide +kernel

def word24_0120 : List Nat := [3, 5, 24, 40, 74, 81, 100, 148, 162, 164, 193, 200, 30, 51]
def tree24_0120 : Cert := .node [(14329,.node [(14838,.node []),(15830,.node [])]),(15350,.node [(13817,.node []),(15849,.node [])]),(6137,.node [(14838,.node []),(15830,.node [])]),(7158,.node [(13787,.node []),(13817,.node []),(15723,.node []),(15819,.node []),(15849,.node [])]),(10233,.node [(14830,.node []),(14838,.node []),(15582,.node []),(15822,.node []),(15830,.node [])]),(11254,.node [(13817,.node []),(15849,.node [])]),(12795,.node [(14324,.node []),(15348,.node []),(16340,.node []),(16368,.node [])]),(12798,.node [(14321,.node []),(15345,.node []),(16353,.node []),(16368,.node [])]),(13051,.node [(15830,.node []),(16340,.node [])]),(13182,.node [(15849,.node []),(16353,.node [])]),(13302,.node [(13817,.node []),(15849,.node [])]),(13305,.node [(14838,.node []),(15830,.node [])]),(13306,.node []),(13691,.node [(15317,.node []),(15318,.node []),(15348,.node []),(16278,.node []),(16340,.node [])]),(13694,.node [(15333,.node []),(15345,.node []),(16325,.node [])]),(13787,.node [(14324,.node []),(15094,.node []),(15222,.node []),(15348,.node []),(16340,.node []),(16368,.node [])]),(13790,.node [(14321,.node []),(15091,.node []),(15345,.node []),(16353,.node []),(16368,.node [])]),(13817,.node [(14838,.node []),(15094,.node []),(15222,.node []),(15286,.node []),(15318,.node []),(15334,.node []),(15346,.node []),(15348,.node []),(15830,.node []),(16278,.node []),(16340,.node [])]),(13820,.node [(14835,.node []),(15091,.node []),(15345,.node []),(15346,.node [])]),(14073,.node [(14830,.node []),(14838,.node []),(15222,.node []),(15286,.node []),(15318,.node []),(15822,.node []),(15830,.node []),(16278,.node [])]),(14142,.node [(15345,.node [])]),(14201,.node [(14830,.node []),(14838,.node []),(15094,.node []),(15286,.node []),(15334,.node []),(15822,.node []),(15830,.node []),(16278,.node [])]),(14204,.node [(14827,.node []),(14835,.node []),(15091,.node []),(15819,.node [])]),(14265,.node [(14838,.node []),(15094,.node []),(15222,.node []),(15582,.node []),(15830,.node [])]),(14293,.node [(14587,.node [])]),(14297,.node [(14838,.node []),(15094,.node []),(15830,.node [])]),(14309,.node [(14590,.node []),(15582,.node [])]),(14313,.node [(14590,.node []),(14838,.node []),(15222,.node []),(15582,.node []),(15830,.node [])]),(14321,.node [(14590,.node []),(14830,.node []),(14838,.node []),(15582,.node []),(15822,.node []),(15830,.node [])]),(14324,.node [(14587,.node []),(14827,.node []),(14835,.node []),(15035,.node []),(15819,.node [])]),(14328,.node [(14835,.node []),(14838,.node []),(15830,.node [])]),(14587,.node [(16325,.node [])]),(14590,.node [(16297,.node []),(16353,.node [])]),(14827,.node [(15348,.node []),(16340,.node []),(16368,.node [])]),(14830,.node [(15345,.node []),(16353,.node []),(16368,.node [])]),(14835,.node []),(14838,.node [(15849,.node []),(16297,.node []),(16353,.node [])]),(15035,.node []),(15091,.node [(15822,.node [])]),(15094,.node [(15819,.node []),(15849,.node []),(16297,.node [])]),(15222,.node [(15819,.node []),(15849,.node []),(16297,.node [])]),(15286,.node [(15723,.node []),(15849,.node [])]),(15317,.node [(15723,.node [])]),(15318,.node [(15723,.node []),(15849,.node [])]),(15333,.node []),(15334,.node [(15849,.node [])]),(15345,.node [(15822,.node [])]),(15346,.node [(15849,.node [])]),(15348,.node [(15723,.node []),(15819,.node []),(15849,.node [])]),(15582,.node [(16297,.node []),(16353,.node [])]),(15723,.node [(16278,.node []),(16340,.node [])]),(15819,.node [(16340,.node []),(16368,.node [])]),(15822,.node [(16353,.node []),(16368,.node [])]),(15830,.node [(15849,.node []),(16297,.node []),(16353,.node [])]),(15849,.node [(16278,.node []),(16340,.node [])]),(16278,.node []),(16297,.node []),(16325,.node []),(16340,.node []),(16353,.node []),(16368,.node [])]
theorem cert24_0120 : Common74.tested7 word24_0120 [7132, 3822, 11581, 10211, 3931, 7351, 13199, 12415] 66 tree24_0120 = true := by decide +kernel

def word24_0121 : List Nat := [3, 5, 24, 40, 74, 84, 100, 140, 146, 162, 193, 200, 51, 53]
def tree24_0121 : Cert := .node [(2039,.node []),(2043,.node []),(5623,.node []),(5627,.node []),(5879,.node []),(5883,.node []),(6134,.node []),(6138,.node []),(10167,.node []),(10171,.node []),(10199,.node []),(10203,.node []),(10229,.node []),(10233,.node []),(13813,.node [(14298,.node [])]),(13817,.node [(14294,.node [])]),(14069,.node [(14266,.node [])]),(14073,.node [(14262,.node [])]),(14262,.node []),(14266,.node []),(14294,.node []),(14298,.node []),(14324,.node []),(14328,.node []),(16368,.node [])]
theorem cert24_0121 : Common74.tested7 word24_0121 [3068, 11502, 7965, 14179, 3803, 3511, 13199, 12415] 66 tree24_0121 = true := by decide +kernel

def word24_0122 : List Nat := [3, 5, 24, 40, 74, 84, 100, 145, 162, 164, 193, 200, 30, 51]
def tree24_0122 : Cert := .node [(6109,.node [(15035,.node []),(15091,.node [])]),(6137,.node []),(10999,.node [(13790,.node []),(14300,.node [])]),(11254,.node []),(13051,.node []),(13278,.node []),(13306,.node []),(13691,.node [(15318,.node [])]),(13790,.node [(15091,.node []),(16229,.node [])]),(14073,.node [(14238,.node []),(15278,.node []),(15318,.node []),(16174,.node [])]),(14201,.node []),(14238,.node []),(14300,.node [(15035,.node []),(15091,.node []),(15723,.node [])]),(14328,.node []),(14587,.node [(15318,.node [])]),(15035,.node [(16229,.node [])]),(15091,.node [(16174,.node [])]),(15278,.node []),(15318,.node [(15723,.node [])]),(15334,.node []),(15346,.node []),(15723,.node [(16368,.node [])]),(16174,.node [(16368,.node [])]),(16229,.node []),(16368,.node [])]
theorem cert24_0122 : Common74.tested7 word24_0122 [7036, 3822, 11677, 10211, 3931, 7351, 13199, 12415] 66 tree24_0122 = true := by decide +kernel

def word24_0123 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 51, 165, 180]
def tree24_0123 : Cert := .node [(12266,.node [(16293,.node [])]),(14842,.node [(16293,.node [])]),(15098,.node [(16293,.node []),(16356,.node [])]),(15255,.node [(16356,.node []),(16360,.node [])]),(15338,.node [(16089,.node []),(16293,.node [])]),(15346,.node [(16105,.node []),(16293,.node [])]),(15609,.node [(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(15864,.node [(16293,.node [])]),(16089,.node [(16230,.node [])]),(16105,.node [(16230,.node [])]),(16120,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16293,.node [(16338,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]),(16326,.node []),(16338,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0123 : Common74.tested7 word24_0123 [10204, 13502, 2941, 14803, 5947, 1783, 15887, 2543] 66 tree24_0123 = true := by decide +kernel

def word24_0124 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 53, 163, 180]
def tree24_0124 : Cert := .node [(16362,.node []),(8170,.node []),(12266,.node [(16293,.node [])]),(14314,.node []),(14842,.node [(16293,.node [])]),(15098,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15338,.node []),(15346,.node []),(15609,.node [(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(15834,.node [(16293,.node [])]),(15850,.node [(16293,.node [])]),(15864,.node [(16230,.node []),(16293,.node [])]),(16090,.node [(16293,.node [])]),(16106,.node [(16293,.node [])]),(16120,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16234,.node [(16325,.node [])]),(16293,.node [(16330,.node []),(16338,.node [])]),(16298,.node [(16325,.node [])]),(16325,.node []),(16326,.node []),(16330,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0124 : Common74.tested7 word24_0124 [10204, 11454, 4989, 14803, 5947, 1783, 15887, 2543] 66 tree24_0124 = true := by decide +kernel

def word24_0125 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 53, 165, 178]
def tree24_0125 : Cert := .node [(12266,.node [(16293,.node [])]),(15098,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15255,.node [(16360,.node [])]),(15338,.node [(16293,.node [])]),(15609,.node [(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(16089,.node [(16230,.node [])]),(16105,.node [(16230,.node [])]),(16120,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16293,.node [(16354,.node []),(16360,.node [])]),(16325,.node []),(16326,.node []),(16329,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0125 : Common74.tested7 word24_0125 [10204, 7358, 9085, 14803, 5947, 1783, 15887, 2543] 66 tree24_0125 = true := by decide +kernel

def word24_0126 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 53, 166, 177]
def tree24_0126 : Cert := .node [(12266,.node [(16293,.node [])]),(14842,.node [(16293,.node [])]),(15098,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15255,.node [(16356,.node [])]),(15338,.node [(16293,.node [])]),(15346,.node [(16293,.node [])]),(15609,.node [(16230,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(15703,.node []),(15707,.node [(16356,.node [])]),(15771,.node [(16356,.node [])]),(15833,.node [(16230,.node [])]),(15834,.node [(16293,.node [])]),(15850,.node [(16293,.node [])]),(15857,.node [(16230,.node [])]),(15864,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16293,.node []),(16325,.node []),(16326,.node []),(16337,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0126 : Common74.tested7 word24_0126 [6108, 11454, 9085, 14803, 5947, 1783, 15887, 2543] 66 tree24_0126 = true := by decide +kernel

def word24_0127 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 54, 165, 177]
def tree24_0127 : Cert := .node [(14751,.node []),(15007,.node []),(15098,.node [(16045,.node []),(16269,.node []),(16293,.node []),(16300,.node [])]),(15247,.node [(16120,.node [])]),(15255,.node [(16108,.node [])]),(15609,.node [(16230,.node [])]),(15703,.node [(16120,.node [])]),(16045,.node []),(16077,.node []),(16089,.node [(16230,.node [])]),(16105,.node [(16230,.node [])]),(16108,.node []),(16120,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16269,.node []),(16293,.node []),(16300,.node [])]
theorem cert24_0127 : Common74.tested7 word24_0127 [4060, 13502, 9085, 14803, 5947, 1783, 15887, 2543] 66 tree24_0127 = true := by decide +kernel

def word24_0128 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 145, 53, 166]
def tree24_0128 : Cert := .node [(8170,.node []),(15338,.node []),(15850,.node []),(15864,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0128 : Common74.tested7 word24_0128 [10204, 7358, 2941, 14803, 10043, 3831, 15887, 4591] 65 tree24_0128 = true := by decide +kernel

def word24_0129 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 145, 54, 165]
def tree24_0129 : Cert := .node [(16105,.node []),(16108,.node []),(16120,.node []),(16300,.node [])]
theorem cert24_0129 : Common74.tested7 word24_0129 [6108, 11454, 2941, 14803, 10043, 3831, 15887, 4591] 65 tree24_0129 = true := by decide +kernel

def word24_0130 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 145, 161, 54]
def tree24_0130 : Cert := .node []
theorem cert24_0130 : Common74.tested7 word24_0130 [10204, 7358, 7037, 14803, 5947, 3831, 15887, 8687] 64 tree24_0130 = true := by decide +kernel

def word24_0131 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 51, 180]
def tree24_0131 : Cert := .node [(14314,.node [(16293,.node [])]),(15338,.node []),(15346,.node []),(16230,.node []),(16293,.node [(16338,.node [])]),(16326,.node []),(16338,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0131 : Common74.tested7 word24_0131 [10204, 11454, 7037, 14803, 3899, 1783, 15887, 4591] 65 tree24_0131 = true := by decide +kernel

def word24_0132 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 53, 54]
def tree24_0132 : Cert := .node [(16108,.node []),(16230,.node []),(16293,.node []),(16300,.node [])]
theorem cert24_0132 : Common74.tested7 word24_0132 [10204, 7358, 2941, 14803, 3899, 1783, 15887, 12783] 65 tree24_0132 = true := by decide +kernel

def word24_0133 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 53, 150]
def tree24_0133 : Cert := .node [(14314,.node []),(15338,.node []),(16353,.node []),(16354,.node []),(16360,.node [])]
theorem cert24_0133 : Common74.tested7 word24_0133 [10204, 7358, 2941, 14803, 3899, 9975, 15887, 4591] 65 tree24_0133 = true := by decide +kernel

def word24_0134 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 53, 166]
def tree24_0134 : Cert := .node [(15338,.node []),(15346,.node []),(16230,.node []),(16293,.node []),(16325,.node []),(16326,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0134 : Common74.tested7 word24_0134 [10204, 7358, 2941, 14803, 12091, 1783, 15887, 4591] 65 tree24_0134 = true := by decide +kernel

def word24_0135 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 53, 178]
def tree24_0135 : Cert := .node [(14314,.node [(16293,.node [])]),(15338,.node []),(16230,.node []),(16293,.node []),(16325,.node []),(16326,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0135 : Common74.tested7 word24_0135 [10204, 7358, 11133, 14803, 3899, 1783, 15887, 4591] 65 tree24_0135 = true := by decide +kernel

def word24_0136 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 53, 180]
def tree24_0136 : Cert := .node [(14314,.node [(16293,.node [])]),(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0136 : Common74.tested7 word24_0136 [10204, 15550, 2941, 14803, 3899, 1783, 15887, 4591] 65 tree24_0136 = true := by decide +kernel

def part24_004 : List (List Nat) := [word24_0107,word24_0108,word24_0109,word24_0110,word24_0111,word24_0112,word24_0113,word24_0114,word24_0115,word24_0116,word24_0117,word24_0118,word24_0119,word24_0120,word24_0121,word24_0122,word24_0123,word24_0124,word24_0125,word24_0126,word24_0127,word24_0128,word24_0129,word24_0130,word24_0131,word24_0132,word24_0133,word24_0134,word24_0135,word24_0136]
theorem done24_004 (U : List Nat) (h : U ∈ part24_004) : fastFinish U = false := by
  simp only [part24_004,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0107
  · exact Common74.sound _ _ _ _ cert24_0108
  · exact Common74.sound _ _ _ _ cert24_0109
  · exact Common74.sound _ _ _ _ cert24_0110
  · exact Common74.sound _ _ _ _ cert24_0111
  · exact Common74.sound _ _ _ _ cert24_0112
  · exact Common74.sound _ _ _ _ cert24_0113
  · exact Common74.sound _ _ _ _ cert24_0114
  · exact Common74.sound _ _ _ _ cert24_0115
  · exact Common74.sound _ _ _ _ cert24_0116
  · exact Common74.sound _ _ _ _ cert24_0117
  · exact Common74.sound _ _ _ _ cert24_0118
  · exact Common74.sound _ _ _ _ cert24_0119
  · exact Common74.sound _ _ _ _ cert24_0120
  · exact Common74.sound _ _ _ _ cert24_0121
  · exact Common74.sound _ _ _ _ cert24_0122
  · exact Common74.sound _ _ _ _ cert24_0123
  · exact Common74.sound _ _ _ _ cert24_0124
  · exact Common74.sound _ _ _ _ cert24_0125
  · exact Common74.sound _ _ _ _ cert24_0126
  · exact Common74.sound _ _ _ _ cert24_0127
  · exact Common74.sound _ _ _ _ cert24_0128
  · exact Common74.sound _ _ _ _ cert24_0129
  · exact Common74.sound _ _ _ _ cert24_0130
  · exact Common74.sound _ _ _ _ cert24_0131
  · exact Common74.sound _ _ _ _ cert24_0132
  · exact Common74.sound _ _ _ _ cert24_0133
  · exact Common74.sound _ _ _ _ cert24_0134
  · exact Common74.sound _ _ _ _ cert24_0135
  · exact Common74.sound _ _ _ _ cert24_0136
end Phase75
#print axioms Phase75.done24_004
