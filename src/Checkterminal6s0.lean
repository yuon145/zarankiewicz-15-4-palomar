module
public import Dataterminal6s0
public import TailCert8
@[expose] public section

namespace EightB.Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1024
def cert6s0 : List Cert :=
 [.node [(817, .node [(690, .node []), (436, .node []), (248, .node [])]), (721, .node [(690, .node []), (436, .node []), (248, .node [])]), (690, .node [(817, .node []), (721, .node []), (436, lastRows [248, 121]), (433, .node []), (425, .node []), (405, lastRows [248]), (248, lastRows [436, 405]), (241, .node []), (229, .node []), (185, .node []), (181, .node []), (155, .node []), (121, lastRows [436]), (55, .node [])]), (689, .node [(436, .node []), (248, .node [])]), (675, .node [(436, lastRows [248]), (248, lastRows [436])]), (436, .node [(817, .node []), (721, .node []), (690, lastRows [248, 121]), (689, .node []), (675, lastRows [248]), (425, .node []), (248, lastRows [690, 675]), (241, .node []), (229, .node []), (185, .node []), (179, .node []), (155, .node []), (121, lastRows [690]), (55, .node [])]), (433, .node [(690, .node []), (248, .node [])]), (425, .node [(690, .node []), (436, .node []), (248, .node [])]), (405, .node [(690, lastRows [248]), (248, lastRows [690])]), (248, .node [(817, .node []), (721, .node []), (690, lastRows [436, 405]), (689, .node []), (675, lastRows [436]), (436, lastRows [690, 675]), (433, .node []), (425, .node []), (405, lastRows [690]), (229, .node []), (181, .node []), (179, .node []), (155, .node []), (55, .node [])]), (241, .node [(690, .node []), (436, .node [])]), (229, .node [(690, .node []), (436, .node []), (248, .node [])]), (185, .node [(690, .node []), (436, .node [])]), (181, .node [(690, .node []), (248, .node [])]), (179, .node [(436, .node []), (248, .node [])]), (155, .node [(690, .node []), (436, .node []), (248, .node [])]), (121, .node [(690, lastRows [436]), (436, lastRows [690])]), (55, .node [(690, .node []), (436, .node []), (248, .node [])])],
  .node [(978, .node []), (972, .node []), (970, .node []), (948, .node []), (946, .node []), (940, .node []), (882, .node []), (876, .node []), (870, .node []), (858, .node []), (854, .node []), (846, .node []), (828, .node []), (822, .node []), (814, .node []), (798, .node []), (760, .node []), (754, .node []), (748, .node []), (732, .node []), (730, .node []), (718, .node []), (700, .node []), (698, .node []), (694, .node []), (670, .node []), (606, .node []), (574, .node []), (504, .node []), (500, .node []), (498, .node []), (492, .node []), (490, .node []), (486, .node []), (474, .node []), (462, .node []), (444, .node []), (438, .node []), (374, .node []), (366, .node []), (252, .node []), (250, .node [])]]
theorem verified6s0 : batch terminal6s0 cert6s0 = true := by decide +kernel
end EightB.Tail
