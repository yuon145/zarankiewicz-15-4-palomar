module
public import Dataterminal0s3
public import TailCert8
@[expose] public section

namespace EightB.Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1024
def cert0s3 : List Cert :=
 [lastRows [837, 789, 781, 653, 589],
  lastRows [849, 837, 805, 803, 787, 781, 779, 721, 713, 651, 595, 589, 587, 555],
  lastRows [837, 812, 789, 781, 589, 557],
  lastRows [812, 805, 557],
  lastRows [709],
  lastRows [812, 803, 682, 557, 555],
  lastRows [722, 721, 713, 707, 682],
  lastRows [682, 675],
  .node [],
  lastRows [692, 661],
  lastRows [684],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  lastRows [837, 805, 781, 709, 589, 565, 557],
  lastRows [709, 661, 653],
  lastRows [837, 812, 781, 716, 589, 557],
  lastRows [716, 709],
  lastRows [716, 692, 684],
  lastRows [692, 684],
  .node [],
  lastRows [713, 653, 651],
  lastRows [722, 721, 713, 689, 675, 661],
  lastRows [684, 682],
  .node [],
  lastRows [713, 689, 677, 653],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  .node [],
  lastRows [716, 589, 557],
  .node [],
  .node [],
  .node [],
  lastRows [803, 675, 555],
  .node [],
  lastRows [716, 684],
  lastRows [684],
  .node [],
  lastRows [818],
  lastRows [805, 803, 681, 675, 565, 557, 555],
  .node [],
  lastRows [713, 709, 707],
  lastRows [805, 803]]
theorem verified0s3 : batch terminal0s3 cert0s3 = true := by decide +kernel
end EightB.Tail
