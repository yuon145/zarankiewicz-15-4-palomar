module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0727 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 97, 140, 168, 194, 196, 150]
def tree24_0727 : Cert := .node [(12025,.node []),(12119,.node []),(12246,.node [(16297,.node [])]),(12280,.node []),(14073,.node [(15710,.node []),(15830,.node [])]),(14167,.node [(15609,.node []),(15610,.node []),(15864,.node [])]),(14294,.node [(15609,.node [])]),(14328,.node []),(15582,.node []),(15606,.node []),(15609,.node []),(15610,.node []),(15612,.node []),(15710,.node []),(15733,.node []),(15734,.node []),(15738,.node []),(15740,.node []),(15830,.node []),(15834,.node []),(15860,.node []),(15864,.node []),(16057,.node []),(16185,.node []),(16278,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0727 : Common74.tested7 word24_0727 [15988, 6062, 3549, 14771, 8011, 15047, 9791, 511] 66 tree24_0727 = true := by decide +kernel

def word24_0728 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 97, 140, 176, 194, 196, 142]
def tree24_0728 : Cert := .node []
theorem cert24_0728 : Common74.tested7 word24_0728 [15988, 6062, 3549, 7603, 15179, 15047, 9791, 511] 66 tree24_0728 = true := by decide +kernel

def word24_0729 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 97, 146, 164, 196, 200, 142]
def tree24_0729 : Cert := .node [(7899,.node []),(7915,.node []),(11995,.node []),(11998,.node [(16297,.node [])]),(12011,.node []),(14043,.node []),(14059,.node []),(14298,.node [(16039,.node []),(16045,.node []),(16293,.node [])]),(16015,.node []),(16023,.node []),(16027,.node []),(16030,.node []),(16039,.node []),(16043,.node []),(16045,.node []),(16173,.node []),(16293,.node []),(16297,.node [])]
theorem cert24_0729 : Common74.tested7 word24_0729 [15988, 7598, 5085, 4019, 15691, 15047, 9791, 511] 66 tree24_0729 = true := by decide +kernel

def word24_0730 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 97, 148, 162, 196, 200, 142]
def tree24_0730 : Cert := .node [(12119,.node []),(12126,.node [(16297,.node [])]),(12135,.node [(14298,.node [])]),(14043,.node []),(14046,.node [(16297,.node [])]),(14059,.node []),(14167,.node []),(14174,.node []),(14183,.node []),(14294,.node [(16171,.node []),(16297,.node [])]),(14298,.node []),(16155,.node []),(16171,.node []),(16297,.node [])]
theorem cert24_0730 : Common74.tested7 word24_0730 [15988, 7086, 5597, 4019, 15691, 15047, 9791, 511] 66 tree24_0730 = true := by decide +kernel

def word24_0731 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 97, 148, 168, 194, 196, 142]
def tree24_0731 : Cert := .node [(7929,.node [(14167,.node []),(14174,.node [])]),(8030,.node [(14073,.node [])]),(8058,.node []),(8184,.node [(14167,.node [])]),(11995,.node []),(11998,.node [(16297,.node [])]),(12011,.node []),(12025,.node []),(12026,.node []),(12119,.node []),(12126,.node []),(12154,.node []),(12246,.node [(16297,.node [])]),(12250,.node []),(12280,.node []),(14073,.node []),(14167,.node [(16297,.node [])]),(14174,.node []),(14202,.node []),(14328,.node []),(16057,.node []),(16158,.node []),(16185,.node []),(16186,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0731 : Common74.tested7 word24_0731 [15988, 6062, 3549, 7091, 15691, 15047, 9791, 511] 66 tree24_0731 = true := by decide +kernel

def word24_0732 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 97, 152, 164, 194, 196, 142]
def tree24_0732 : Cert := .node [(7929,.node []),(7930,.node []),(8184,.node []),(11995,.node []),(12011,.node []),(12025,.node []),(12026,.node []),(12154,.node []),(12250,.node []),(12280,.node []),(14043,.node []),(14046,.node [(16297,.node [])]),(14059,.node []),(14073,.node []),(14074,.node []),(14328,.node []),(16030,.node []),(16057,.node []),(16058,.node []),(16185,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0732 : Common74.tested7 word24_0732 [15988, 6062, 3037, 7603, 15691, 15047, 9791, 511] 66 tree24_0732 = true := by decide +kernel

def word24_0733 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 138, 145, 164, 196, 204]
def tree24_0733 : Cert := .node [(16316,.node []),(7162,.node []),(7929,.node [(15262,.node [])]),(7932,.node [(15247,.node [])]),(8124,.node []),(8172,.node []),(8184,.node []),(10234,.node [(15247,.node []),(15277,.node []),(15789,.node []),(16297,.node []),(16300,.node [])]),(11258,.node [(15789,.node [])]),(11995,.node [(15286,.node []),(15292,.node []),(15789,.node []),(15804,.node []),(15852,.node []),(16300,.node []),(16308,.node [])]),(11998,.node [(15277,.node []),(16297,.node [])]),(12025,.node [(15262,.node []),(15271,.node [])]),(12028,.node [(15247,.node []),(15275,.node [])]),(12190,.node [(15609,.node [])]),(12220,.node []),(12238,.node [(15609,.node []),(16057,.node [])]),(12250,.node [(15789,.node [])]),(12268,.node []),(12280,.node []),(14268,.node []),(14842,.node []),(15247,.node []),(15262,.node []),(15271,.node []),(15275,.node []),(15277,.node []),(15286,.node []),(15290,.node []),(15292,.node []),(15609,.node []),(15612,.node []),(15789,.node []),(15804,.node []),(15852,.node []),(15864,.node []),(16057,.node []),(16060,.node []),(16155,.node []),(16158,.node []),(16185,.node []),(16188,.node []),(16284,.node []),(16297,.node []),(16300,.node []),(16308,.node []),(16312,.node [])]
theorem cert24_0733 : Common74.tested7 word24_0733 [15220, 15534, 2013, 7603, 15179, 14023, 3647, 511] 66 tree24_0733 = true := by decide +kernel

def word24_0734 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 138, 148, 161, 196, 204]
def tree24_0734 : Cert := .node [(7162,.node []),(7932,.node []),(8124,.node []),(8172,.node []),(8184,.node []),(10234,.node []),(11258,.node []),(11998,.node []),(12028,.node [(15271,.node [])]),(12190,.node [(15609,.node [])]),(12220,.node [(15271,.node [])]),(12238,.node [(15609,.node [])]),(12250,.node [(15271,.node [])]),(12268,.node [(15271,.node []),(15286,.node [])]),(12280,.node [(15271,.node [])]),(14842,.node []),(15262,.node []),(15271,.node []),(15286,.node []),(15290,.node []),(15292,.node []),(15609,.node []),(15864,.node []),(16312,.node [])]
theorem cert24_0734 : Common74.tested7 word24_0734 [14196, 15534, 3037, 7603, 15179, 14023, 3647, 511] 66 tree24_0734 = true := by decide +kernel

def word24_0735 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 138, 148, 196, 224, 141]
def tree24_0735 : Cert := .node [(10234,.node [(15277,.node []),(16269,.node [])]),(11258,.node [(12205,.node []),(14253,.node []),(15277,.node []),(16269,.node [])]),(12025,.node [(15262,.node []),(15286,.node []),(15290,.node []),(15292,.node [])]),(12028,.node [(15290,.node [])]),(12154,.node [(15277,.node []),(16269,.node [])]),(12205,.node [(14842,.node []),(15098,.node []),(15290,.node [])]),(12220,.node [(15097,.node []),(15098,.node [])]),(12268,.node [(15290,.node [])]),(12280,.node [(15277,.node [])]),(13818,.node [(15277,.node []),(16269,.node [])]),(14073,.node [(15262,.node []),(15286,.node []),(15290,.node []),(15292,.node []),(16284,.node [])]),(14074,.node [(15277,.node []),(15292,.node []),(16269,.node []),(16284,.node [])]),(14076,.node [(15290,.node [])]),(14253,.node [(14842,.node []),(15094,.node []),(15098,.node [])]),(14266,.node [(15097,.node []),(15100,.node []),(16089,.node []),(16092,.node [])]),(14268,.node [(15097,.node []),(15098,.node []),(16089,.node [])]),(14842,.node []),(15070,.node []),(15094,.node []),(15097,.node []),(15098,.node []),(15100,.node []),(15262,.node []),(15277,.node []),(15286,.node [(16089,.node [])]),(15290,.node []),(15292,.node []),(16089,.node []),(16092,.node []),(16269,.node []),(16284,.node [])]
theorem cert24_0735 : Common74.tested7 word24_0735 [8052, 15534, 5085, 7603, 15179, 11975, 9791, 511] 66 tree24_0735 = true := by decide +kernel

def word24_0736 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 138, 164, 196, 208, 141]
def tree24_0736 : Cert := .node [(4090,.node [(14253,.node []),(15277,.node [])]),(6138,.node [(12205,.node []),(15277,.node []),(16269,.node [])]),(11258,.node [(12205,.node []),(14253,.node []),(15277,.node []),(16269,.node [])]),(12022,.node []),(12025,.node [(15292,.node [])]),(12028,.node []),(12205,.node [(13306,.node []),(14322,.node []),(15226,.node []),(15352,.node [])]),(12214,.node [(15097,.node []),(16089,.node [])]),(12220,.node [(15097,.node [])]),(12262,.node [(14073,.node [])]),(12268,.node []),(12274,.node [(14253,.node []),(15277,.node [])]),(12280,.node [(15277,.node [])]),(13306,.node [(14253,.node []),(15277,.node []),(16269,.node [])]),(14073,.node [(15292,.node [])]),(14253,.node [(15226,.node []),(15352,.node [])]),(14262,.node [(15097,.node []),(16089,.node [])]),(14268,.node [(15097,.node [])]),(14322,.node [(15277,.node []),(16269,.node [])]),(14328,.node [(15277,.node [])]),(15097,.node []),(15226,.node [(16269,.node [])]),(15277,.node []),(15292,.node []),(15352,.node []),(16089,.node []),(16269,.node []),(16284,.node []),(16344,.node [])]
theorem cert24_0736 : Common74.tested7 word24_0736 [8052, 15534, 5085, 7603, 12107, 15047, 9791, 511] 66 tree24_0736 = true := by decide +kernel

def word24_0737 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 164, 194, 196]
def tree24_0737 : Cert := .node [(6138,.node []),(8184,.node []),(12025,.node []),(12280,.node []),(14268,.node []),(15612,.node [])]
theorem cert24_0737 : Common74.tested7 word24_0737 [15220, 11950, 5597, 15795, 15179, 14023, 3647, 511] 65 tree24_0737 = true := by decide +kernel

def word24_0738 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 164, 194, 204]
def tree24_0738 : Cert := .node [(6138,.node []),(8184,.node []),(10234,.node []),(12025,.node [(15774,.node []),(15822,.node [])]),(12280,.node []),(13818,.node []),(14266,.node []),(14268,.node []),(14842,.node []),(15582,.node [(16185,.node [])]),(15612,.node []),(15774,.node []),(15804,.node []),(15822,.node []),(15834,.node []),(15852,.node []),(15864,.node []),(16185,.node []),(16284,.node []),(16312,.node [])]
theorem cert24_0738 : Common74.tested7 word24_0738 [15220, 11950, 5597, 7603, 15179, 14023, 3647, 511] 66 tree24_0738 = true := by decide +kernel

def word24_0739 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 164, 200, 198]
def tree24_0739 : Cert := .node [(6138,.node []),(7929,.node []),(8184,.node []),(10234,.node []),(12025,.node []),(12280,.node []),(13818,.node []),(14251,.node []),(14266,.node []),(14842,.node []),(15579,.node []),(15609,.node []),(15834,.node []),(15864,.node []),(16057,.node []),(16185,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0739 : Common74.tested7 word24_0739 [15220, 7854, 5597, 11699, 15179, 14023, 3647, 511] 66 tree24_0739 = true := by decide +kernel

def word24_0740 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 168, 194, 196]
def tree24_0740 : Cert := .node [(6138,.node []),(12025,.node []),(12280,.node []),(14268,.node []),(16185,.node []),(16312,.node [])]
theorem cert24_0740 : Common74.tested7 word24_0740 [15220, 11950, 7645, 13747, 15179, 14023, 3647, 511] 65 tree24_0740 = true := by decide +kernel

def word24_0741 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 168, 196, 198]
def tree24_0741 : Cert := .node [(7929,.node []),(8184,.node []),(10234,.node []),(11770,.node [(14253,.node [])]),(12025,.node []),(12259,.node [(14268,.node [])]),(12274,.node [(14253,.node []),(15609,.node [])]),(12280,.node []),(14253,.node []),(14268,.node []),(14842,.node []),(15609,.node []),(15738,.node []),(15864,.node []),(16057,.node []),(16185,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0741 : Common74.tested7 word24_0741 [15220, 7854, 3549, 13747, 15179, 14023, 3647, 511] 66 tree24_0741 = true := by decide +kernel

def word24_0742 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 194, 196, 172]
def tree24_0742 : Cert := .node [(4090,.node []),(8124,.node []),(11770,.node []),(12274,.node []),(12280,.node []),(14073,.node []),(14328,.node []),(14842,.node []),(15612,.node []),(15738,.node []),(15804,.node []),(15852,.node []),(15864,.node []),(16185,.node []),(16284,.node []),(16312,.node [])]
theorem cert24_0742 : Common74.tested7 word24_0742 [15220, 13998, 3549, 7603, 15179, 7879, 9791, 511] 66 tree24_0742 = true := by decide +kernel

def word24_0743 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 145, 196, 224, 142]
def tree24_0743 : Cert := .node [(14330,.node []),(16301,.node []),(16316,.node []),(6138,.node [(15277,.node [])]),(7162,.node [(12205,.node []),(14253,.node [])]),(7929,.node []),(7932,.node []),(8058,.node []),(8109,.node [(13306,.node [])]),(8124,.node []),(8172,.node []),(8184,.node []),(10234,.node [(15277,.node []),(15719,.node []),(15789,.node []),(16269,.node []),(16293,.node [])]),(12205,.node [(13306,.node []),(13818,.node []),(14298,.node []),(14322,.node []),(14842,.node []),(15738,.node [])]),(12220,.node [(15719,.node [])]),(13306,.node [(15789,.node []),(16045,.node [])]),(13818,.node [(15277,.node []),(16173,.node [])]),(14073,.node [(15262,.node []),(15719,.node []),(15738,.node [])]),(14074,.node [(15277,.node [])]),(14076,.node [(15719,.node []),(15738,.node [])]),(14202,.node [(15609,.node []),(15612,.node []),(15789,.node [])]),(14253,.node [(14842,.node []),(15738,.node [])]),(14266,.node []),(14268,.node [(15719,.node [])]),(14298,.node []),(14314,.node []),(14316,.node []),(14322,.node []),(14328,.node []),(14842,.node []),(15262,.node [(15609,.node [])]),(15277,.node []),(15286,.node []),(15290,.node []),(15292,.node []),(15609,.node []),(15612,.node []),(15719,.node []),(15738,.node []),(15789,.node []),(15804,.node []),(15852,.node []),(15864,.node []),(16045,.node []),(16053,.node []),(16057,.node []),(16060,.node []),(16173,.node []),(16181,.node []),(16185,.node []),(16186,.node []),(16188,.node []),(16269,.node []),(16284,.node []),(16293,.node []),(16297,.node []),(16300,.node []),(16308,.node []),(16312,.node [])]
theorem cert24_0743 : Common74.tested7 word24_0743 [15220, 7854, 5597, 7603, 15179, 11975, 9791, 511] 66 tree24_0743 = true := by decide +kernel

def word24_0744 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 146, 164, 193, 200]
def tree24_0744 : Cert := .node [(6138,.node []),(10234,.node []),(12259,.node []),(13818,.node []),(14328,.node []),(14842,.node []),(15352,.node []),(15834,.node []),(15850,.node []),(16344,.node []),(16360,.node [])]
theorem cert24_0744 : Common74.tested7 word24_0744 [12148, 15022, 13789, 7603, 15179, 14023, 3647, 511] 65 tree24_0744 = true := by decide +kernel

def word24_0745 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 146, 164, 193, 204]
def tree24_0745 : Cert := .node [(6138,.node [(15719,.node [])]),(10234,.node [(15719,.node [])]),(12259,.node [(14268,.node []),(15582,.node []),(15774,.node [])]),(13818,.node []),(14076,.node []),(14268,.node [(15719,.node [])]),(14316,.node []),(14328,.node [(15719,.node [])]),(14842,.node []),(15097,.node []),(15352,.node []),(15582,.node []),(15719,.node [(16284,.node [])]),(15774,.node []),(15822,.node []),(15834,.node []),(15846,.node []),(15850,.node []),(15852,.node []),(16092,.node []),(16284,.node []),(16332,.node []),(16344,.node []),(16360,.node [])]
theorem cert24_0745 : Common74.tested7 word24_0745 [12148, 15022, 5597, 7603, 15179, 14023, 3647, 511] 66 tree24_0745 = true := by decide +kernel

def word24_0746 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 146, 164, 196, 201]
def tree24_0746 : Cert := .node [(6138,.node [(16269,.node [])]),(8163,.node []),(10234,.node [(14253,.node []),(15719,.node []),(15759,.node []),(15789,.node []),(16269,.node []),(16297,.node [])]),(12259,.node [(14268,.node []),(15774,.node []),(16284,.node [])]),(13818,.node [(16269,.node [])]),(14073,.node [(15774,.node [])]),(14076,.node [(15787,.node [])]),(14253,.node [(14842,.node []),(15834,.node [])]),(14268,.node [(15579,.node []),(15595,.node [])]),(14316,.node []),(14328,.node [(15759,.node [])]),(14842,.node []),(15097,.node []),(15352,.node []),(15579,.node []),(15582,.node []),(15595,.node []),(15719,.node []),(15759,.node []),(15774,.node []),(15783,.node []),(15787,.node []),(15789,.node []),(15822,.node []),(15834,.node []),(15843,.node []),(15846,.node []),(15850,.node []),(15852,.node []),(16089,.node []),(16092,.node []),(16105,.node []),(16269,.node []),(16284,.node []),(16297,.node []),(16332,.node []),(16344,.node []),(16353,.node []),(16360,.node [])]
theorem cert24_0746 : Common74.tested7 word24_0746 [8052, 15022, 9693, 7603, 15179, 14023, 3647, 511] 66 tree24_0746 = true := by decide +kernel

def word24_0747 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 146, 164, 200, 197]
def tree24_0747 : Cert := .node [(6138,.node [(14253,.node []),(15759,.node []),(15789,.node []),(16269,.node []),(16297,.node [])]),(8163,.node [(14268,.node []),(15774,.node [])]),(10234,.node [(14253,.node []),(15789,.node []),(16105,.node []),(16269,.node []),(16297,.node []),(16353,.node [])]),(12259,.node [(14268,.node []),(14328,.node []),(16284,.node [])]),(13818,.node [(14253,.node []),(15789,.node []),(16269,.node []),(16297,.node [])]),(14073,.node [(15774,.node [])]),(14253,.node [(14842,.node []),(15834,.node []),(15850,.node [])]),(14268,.node [(15579,.node []),(15595,.node []),(15787,.node []),(15843,.node []),(15850,.node [])]),(14328,.node [(15759,.node []),(15783,.node []),(15787,.node []),(15789,.node [])]),(14842,.node []),(15097,.node []),(15352,.node []),(15579,.node []),(15595,.node []),(15759,.node []),(15774,.node [(16353,.node [])]),(15783,.node [(16344,.node [])]),(15787,.node []),(15789,.node []),(15834,.node []),(15843,.node [(16284,.node [])]),(15850,.node []),(16089,.node []),(16105,.node []),(16269,.node []),(16284,.node []),(16297,.node []),(16344,.node []),(16353,.node []),(16360,.node [])]
theorem cert24_0747 : Common74.tested7 word24_0747 [8052, 15022, 5597, 11699, 15179, 14023, 3647, 511] 66 tree24_0747 = true := by decide +kernel

def word24_0748 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 161, 196, 208, 142]
def tree24_0748 : Cert := .node [(7929,.node []),(8184,.node []),(11770,.node [(14253,.node [])]),(12205,.node [(13306,.node []),(13818,.node []),(14322,.node []),(15738,.node [])]),(12214,.node []),(12220,.node [(15719,.node [])]),(13306,.node [(14253,.node []),(15719,.node []),(15789,.node []),(16297,.node [])]),(13818,.node []),(14070,.node []),(14073,.node [(15719,.node []),(15738,.node [])]),(14076,.node [(15738,.node [])]),(14253,.node [(15738,.node [])]),(14262,.node []),(14268,.node [(15719,.node [])]),(14310,.node [(16185,.node [])]),(14316,.node []),(14322,.node []),(14328,.node [(15719,.node [])]),(15609,.node []),(15612,.node []),(15719,.node []),(15738,.node []),(15789,.node []),(15804,.node []),(15852,.node []),(15864,.node []),(16057,.node []),(16185,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0748 : Common74.tested7 word24_0748 [15220, 7854, 5597, 7603, 12107, 15047, 9791, 511] 66 tree24_0748 = true := by decide +kernel

def word24_0749 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 164, 193, 200, 150]
def tree24_0749 : Cert := .node [(7674,.node []),(8184,.node []),(11258,.node [(16297,.node [])]),(12259,.node [(15352,.node [])]),(13306,.node [(16297,.node [])]),(14307,.node []),(14842,.node []),(15352,.node []),(15787,.node []),(15834,.node []),(15850,.node []),(16297,.node []),(16344,.node []),(16360,.node [])]
theorem cert24_0749 : Common74.tested7 word24_0749 [14196, 7854, 6621, 11699, 8011, 15047, 9791, 511] 66 tree24_0749 = true := by decide +kernel

def word24_0750 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 164, 194, 196, 153]
def tree24_0750 : Cert := .node [(11258,.node []),(11770,.node [(15277,.node [])]),(12025,.node []),(12259,.node [(15292,.node [])]),(12274,.node [(15277,.node [])]),(12280,.node []),(13306,.node []),(13818,.node [(15277,.node [])]),(14073,.node []),(14307,.node []),(14322,.node []),(14328,.node []),(14842,.node []),(15277,.node [(15610,.node [])]),(15290,.node []),(15292,.node []),(15582,.node []),(15606,.node []),(15609,.node []),(15610,.node []),(15612,.node []),(16057,.node [])]
theorem cert24_0750 : Common74.tested7 word24_0750 [8052, 13998, 10717, 7603, 8011, 15047, 9791, 511] 66 tree24_0750 = true := by decide +kernel

def word24_0751 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 164, 196, 208, 139]
def tree24_0751 : Cert := .node [(11258,.node []),(11770,.node []),(12025,.node []),(12274,.node []),(12280,.node []),(13306,.node []),(13818,.node []),(14073,.node [(15226,.node [])]),(14322,.node []),(14328,.node []),(15097,.node []),(15226,.node []),(15352,.node []),(16089,.node []),(16344,.node [])]
theorem cert24_0751 : Common74.tested7 word24_0751 [8052, 7854, 12765, 7603, 12107, 15047, 9791, 511] 66 tree24_0751 = true := by decide +kernel

def word24_0752 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 140, 168, 194, 196, 149]
def tree24_0752 : Cert := .node [(11258,.node [(15789,.node []),(16269,.node [])]),(12025,.node []),(14073,.node []),(14328,.node []),(15277,.node []),(15292,.node []),(15609,.node []),(15612,.node []),(15789,.node []),(15804,.node []),(16057,.node []),(16185,.node []),(16269,.node []),(16284,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0752 : Common74.tested7 word24_0752 [8052, 13998, 3549, 14771, 8011, 15047, 9791, 511] 66 tree24_0752 = true := by decide +kernel

def word24_0753 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 145, 164, 196, 200, 142]
def tree24_0753 : Cert := .node [(7674,.node []),(7929,.node []),(8184,.node []),(11770,.node []),(12025,.node [(15774,.node []),(16158,.node [])]),(12028,.node [(15759,.node []),(16155,.node [])]),(12205,.node [(13306,.node []),(13818,.node []),(14298,.node [])]),(12220,.node [(14043,.node [])]),(12268,.node [(14043,.node [])]),(12280,.node []),(13306,.node [(15759,.node []),(15789,.node []),(16143,.node []),(16151,.node []),(16155,.node []),(16158,.node []),(16173,.node []),(16181,.node []),(16185,.node []),(16188,.node [])]),(13818,.node []),(14043,.node [(15798,.node []),(15804,.node []),(16188,.node [])]),(14073,.node [(15774,.node []),(15783,.node []),(16158,.node [])]),(14298,.node []),(14328,.node []),(15759,.node []),(15774,.node []),(15783,.node []),(15787,.node []),(15789,.node []),(15798,.node []),(15802,.node []),(15804,.node []),(16057,.node []),(16143,.node []),(16151,.node []),(16155,.node []),(16158,.node []),(16173,.node []),(16181,.node []),(16185,.node []),(16188,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0753 : Common74.tested7 word24_0753 [15732, 7854, 5085, 4019, 15691, 15047, 9791, 511] 66 tree24_0753 = true := by decide +kernel

def word24_0754 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 146, 164, 196, 200, 141]
def tree24_0754 : Cert := .node [(16301,.node [(13306,.node [])]),(7162,.node [(14253,.node []),(15789,.node []),(16045,.node []),(16269,.node [])]),(7674,.node [(14253,.node []),(15277,.node [])]),(7899,.node [(12268,.node []),(15292,.node [])]),(7915,.node [(15292,.node [])]),(8079,.node [(13306,.node []),(15352,.node [])]),(8094,.node [(14307,.node []),(15097,.node [])]),(8103,.node []),(8107,.node []),(8109,.node [(13306,.node [])]),(8154,.node [(14247,.node []),(14253,.node []),(15277,.node [])]),(8163,.node []),(8170,.node []),(11258,.node [(14253,.node []),(15789,.node []),(16045,.node []),(16105,.node []),(16269,.node [])]),(12135,.node [(13306,.node [])]),(12199,.node []),(12205,.node [(13306,.node [])]),(12259,.node []),(12262,.node [(15097,.node []),(16089,.node [])]),(12268,.node [(15097,.node [])]),(13306,.node [(14253,.node []),(15277,.node []),(15789,.node []),(16045,.node []),(16173,.node []),(16269,.node []),(16293,.node []),(16297,.node []),(16300,.node [])]),(14247,.node [(15352,.node []),(15609,.node []),(15864,.node []),(16344,.node [])]),(14253,.node [(15352,.node [])]),(14307,.node [(15292,.node []),(15612,.node []),(15804,.node []),(16284,.node [])]),(15097,.node []),(15277,.node []),(15292,.node []),(15352,.node []),(15609,.node []),(15612,.node []),(15789,.node []),(15804,.node []),(15852,.node []),(15864,.node []),(16045,.node []),(16089,.node []),(16105,.node []),(16173,.node []),(16269,.node []),(16284,.node []),(16293,.node []),(16297,.node []),(16300,.node []),(16344,.node []),(16353,.node []),(16360,.node [])]
theorem cert24_0754 : Common74.tested7 word24_0754 [8052, 15534, 5085, 4019, 15691, 15047, 9791, 511] 66 tree24_0754 = true := by decide +kernel

def word24_0755 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 148, 161, 196, 200, 142]
def tree24_0755 : Cert := .node [(7674,.node []),(7929,.node []),(8184,.node []),(11770,.node [(14253,.node [])]),(12025,.node [(14238,.node []),(14286,.node []),(15774,.node [])]),(12028,.node [(16155,.node [])]),(12205,.node [(13306,.node []),(13818,.node []),(14298,.node [])]),(12220,.node [(14043,.node [])]),(12268,.node [(14043,.node []),(16155,.node [])]),(12280,.node [(14223,.node []),(15759,.node [])]),(13306,.node [(14253,.node []),(15759,.node []),(15789,.node []),(16155,.node []),(16297,.node [])]),(13818,.node []),(14043,.node [(15798,.node [])]),(14046,.node [(16185,.node [])]),(14073,.node [(15783,.node []),(15798,.node [])]),(14076,.node [(16155,.node [])]),(14223,.node []),(14238,.node []),(14253,.node []),(14268,.node []),(14286,.node []),(14298,.node [(15783,.node [])]),(14316,.node []),(14328,.node [(15783,.node [])]),(15759,.node []),(15774,.node []),(15783,.node []),(15787,.node []),(15789,.node []),(15798,.node []),(15802,.node []),(15804,.node []),(16057,.node []),(16155,.node []),(16185,.node []),(16297,.node []),(16312,.node [])]
theorem cert24_0755 : Common74.tested7 word24_0755 [15220, 7854, 5597, 4019, 15691, 15047, 9791, 511] 66 tree24_0755 = true := by decide +kernel

def word24_0756 : List Nat := [3, 5, 24, 41, 50, 52, 74, 81, 98, 148, 162, 196, 200, 141]
def tree24_0756 : Cert := .node [(11770,.node [(14253,.node []),(16105,.node [])]),(12205,.node []),(12268,.node [(14043,.node []),(15609,.node [])]),(13306,.node [(15789,.node [])]),(14043,.node [(15804,.node [])]),(14059,.node [(15804,.node [])]),(14251,.node [(15612,.node [])]),(14253,.node []),(15097,.node []),(15352,.node []),(15609,.node []),(15612,.node []),(15789,.node []),(15804,.node []),(16089,.node []),(16105,.node []),(16297,.node [])]
theorem cert24_0756 : Common74.tested7 word24_0756 [8052, 15022, 5597, 4019, 15691, 15047, 9791, 511] 66 tree24_0756 = true := by decide +kernel

def part24_029 : List (List Nat) := [word24_0727,word24_0728,word24_0729,word24_0730,word24_0731,word24_0732,word24_0733,word24_0734,word24_0735,word24_0736,word24_0737,word24_0738,word24_0739,word24_0740,word24_0741,word24_0742,word24_0743,word24_0744,word24_0745,word24_0746,word24_0747,word24_0748,word24_0749,word24_0750,word24_0751,word24_0752,word24_0753,word24_0754,word24_0755,word24_0756]
theorem done24_029 (U : List Nat) (h : U ∈ part24_029) : fastFinish U = false := by
  simp only [part24_029,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0727
  · exact Common74.sound _ _ _ _ cert24_0728
  · exact Common74.sound _ _ _ _ cert24_0729
  · exact Common74.sound _ _ _ _ cert24_0730
  · exact Common74.sound _ _ _ _ cert24_0731
  · exact Common74.sound _ _ _ _ cert24_0732
  · exact Common74.sound _ _ _ _ cert24_0733
  · exact Common74.sound _ _ _ _ cert24_0734
  · exact Common74.sound _ _ _ _ cert24_0735
  · exact Common74.sound _ _ _ _ cert24_0736
  · exact Common74.sound _ _ _ _ cert24_0737
  · exact Common74.sound _ _ _ _ cert24_0738
  · exact Common74.sound _ _ _ _ cert24_0739
  · exact Common74.sound _ _ _ _ cert24_0740
  · exact Common74.sound _ _ _ _ cert24_0741
  · exact Common74.sound _ _ _ _ cert24_0742
  · exact Common74.sound _ _ _ _ cert24_0743
  · exact Common74.sound _ _ _ _ cert24_0744
  · exact Common74.sound _ _ _ _ cert24_0745
  · exact Common74.sound _ _ _ _ cert24_0746
  · exact Common74.sound _ _ _ _ cert24_0747
  · exact Common74.sound _ _ _ _ cert24_0748
  · exact Common74.sound _ _ _ _ cert24_0749
  · exact Common74.sound _ _ _ _ cert24_0750
  · exact Common74.sound _ _ _ _ cert24_0751
  · exact Common74.sound _ _ _ _ cert24_0752
  · exact Common74.sound _ _ _ _ cert24_0753
  · exact Common74.sound _ _ _ _ cert24_0754
  · exact Common74.sound _ _ _ _ cert24_0755
  · exact Common74.sound _ _ _ _ cert24_0756
end Phase75
#print axioms Phase75.done24_029
