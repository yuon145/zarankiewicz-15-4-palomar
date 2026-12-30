module
public import QuickDefs
@[expose] public section

namespace Quick74
open Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000
def word24 : List Nat := [3, 12, 19, 37, 42, 52, 69, 84, 104, 137, 152, 162, 194, 208]
def tree24 : Cert := .node [(15998,.node []),(7806,.node [(14297,.node []),(14321,.node []),(16353,.node [])]),(7870,.node [(14297,.node []),(14321,.node []),(16329,.node [])]),(7902,.node [(14201,.node []),(14265,.node []),(16297,.node [])]),(7926,.node [(14201,.node []),(14265,.node []),(16233,.node [])]),(11639,.node [(15070,.node [])]),(11902,.node []),(12094,.node []),(12150,.node []),(12156,.node []),(12220,.node []),(12252,.node []),(12276,.node []),(13950,.node []),(14142,.node []),(14195,.node [(15038,.node [])]),(14198,.node []),(14201,.node [(15038,.node []),(15070,.node []),(15094,.node [])]),(14204,.node []),(14265,.node [(14974,.node []),(15070,.node [])]),(14268,.node []),(14297,.node [(14974,.node []),(15038,.node [])]),(14300,.node []),(14321,.node [(14974,.node [])]),(14324,.node []),(14974,.node []),(15038,.node []),(15070,.node []),(15094,.node []),(15486,.node []),(15934,.node []),(15966,.node []),(15979,.node []),(15982,.node []),(15990,.node []),(15994,.node []),(15996,.node []),(16060,.node []),(16092,.node []),(16116,.node []),(16171,.node []),(16174,.node []),(16227,.node []),(16230,.node []),(16233,.node []),(16236,.node []),(16297,.node []),(16300,.node []),(16329,.node []),(16332,.node []),(16353,.node []),(16356,.node [])]
theorem cert24 : tested word24 [15794, 10218, 16149, 14573, 7003, 14023, 3647, 511] 66 tree24 = true := by decide +kernel
end Quick74
#print axioms Quick74.cert24
