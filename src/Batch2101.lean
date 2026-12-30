module
public import CommonNeighbors
@[expose] public section

namespace Exterior21
open Phase72 Review73
set_option maxRecDepth 45000
set_option maxHeartbeats 10000000

def word21_012 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 134, 152, 161, 208, 224]
def tree21_012 : Cert := .node [(6013,.node [(12214,.node []),(12262,.node []),(15262,.node []),(15286,.node []),(16054,.node [])]),(6910,.node [(12141,.node [])]),(7549,.node [(12262,.node []),(15307,.node [])]),(7926,.node [(10109,.node []),(12141,.node [])]),(8039,.node [(15262,.node [])]),(8045,.node [(12214,.node []),(12262,.node []),(15038,.node []),(15262,.node []),(15286,.node []),(16054,.node [])]),(8060,.node [(12135,.node []),(12199,.node []),(12259,.node []),(12262,.node []),(15083,.node []),(15271,.node []),(15307,.node []),(15331,.node []),(16039,.node []),(16099,.node [])]),(8103,.node []),(8118,.node [(10109,.node []),(12141,.node []),(13181,.node []),(13949,.node []),(15213,.node []),(15981,.node [])]),(8163,.node []),(8166,.node [(10109,.node []),(12141,.node [])]),(8180,.node [(12135,.node []),(12141,.node []),(15211,.node [])]),(10109,.node [(15086,.node []),(15262,.node []),(15310,.node []),(16054,.node []),(16102,.node [])]),(12135,.node []),(12141,.node [(13054,.node []),(14070,.node []),(15038,.node []),(15262,.node []),(16054,.node [])]),(12199,.node []),(12214,.node [(13949,.node []),(15981,.node [])]),(12259,.node []),(12262,.node [(13949,.node [])]),(13054,.node []),(13181,.node []),(13949,.node []),(14070,.node []),(15038,.node []),(15083,.node []),(15086,.node []),(15166,.node []),(15207,.node []),(15211,.node []),(15213,.node []),(15214,.node []),(15262,.node []),(15271,.node []),(15286,.node []),(15307,.node []),(15310,.node []),(15331,.node []),(15334,.node []),(15975,.node []),(15981,.node []),(16039,.node []),(16054,.node []),(16099,.node []),(16102,.node [])]
theorem cert21_012 : Common74.tested7 word21_012 [14250, 15702, 15785, 15061, 11123, 5839, 3647, 511] 66 tree21_012 = true := by decide +kernel

def word21_013 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 134, 152, 176, 193, 224]
def tree21_013 : Cert := .node [(6910,.node []),(7926,.node [(10109,.node []),(14141,.node []),(15259,.node [])]),(8087,.node [(15214,.node [])]),(8093,.node [(15214,.node [])]),(8103,.node []),(8117,.node [(15214,.node [])]),(8118,.node [(10109,.node []),(14141,.node [])]),(8156,.node []),(8166,.node [(10109,.node []),(11133,.node []),(14141,.node []),(15165,.node []),(15259,.node [])]),(8180,.node [(14141,.node []),(15259,.node [])]),(10109,.node [(15086,.node []),(15262,.node []),(15310,.node []),(16054,.node []),(16102,.node [])]),(11006,.node [(14231,.node []),(14237,.node []),(14261,.node [])]),(11133,.node []),(12022,.node [(14141,.node []),(14237,.node [])]),(14013,.node [(15214,.node [])]),(14141,.node [(15086,.node []),(15310,.node []),(16102,.node [])]),(14231,.node []),(14237,.node [(15214,.node [])]),(14247,.node []),(14261,.node []),(14262,.node []),(14310,.node []),(15037,.node []),(15038,.node []),(15086,.node []),(15165,.node []),(15166,.node []),(15214,.node []),(15255,.node []),(15259,.node []),(15261,.node []),(15262,.node []),(15271,.node []),(15285,.node []),(15286,.node []),(15310,.node []),(15334,.node []),(16023,.node []),(16029,.node []),(16039,.node []),(16053,.node []),(16054,.node []),(16102,.node [])]
theorem cert21_013 : Common74.tested7 word21_013 [12202, 15702, 15785, 15061, 13171, 5839, 3647, 511] 66 tree21_013 = true := by decide +kernel

def word21_014 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 134, 161, 176, 200, 208]
def tree21_014 : Cert := .node [(5886,.node [(8045,.node []),(12141,.node []),(14189,.node []),(15981,.node [])]),(6910,.node [(14189,.node [])]),(7037,.node [(12235,.node []),(12238,.node []),(12262,.node []),(14070,.node []),(16102,.node []),(16114,.node [])]),(7915,.node [(14204,.node []),(14324,.node [])]),(7918,.node [(13181,.node []),(13693,.node []),(14189,.node []),(14204,.node [])]),(7930,.node [(13181,.node []),(14189,.node [])]),(8039,.node []),(8043,.node []),(8045,.node [(9982,.node []),(13950,.node []),(14070,.node []),(15094,.node []),(16114,.node [])]),(8046,.node []),(8103,.node []),(8139,.node [(11133,.node [])]),(8142,.node [(11133,.node []),(13181,.node []),(14973,.node [])]),(8163,.node []),(8166,.node [(11133,.node []),(14973,.node [])]),(9982,.node []),(11006,.node []),(11133,.node [(14262,.node [])]),(12011,.node [(14204,.node [])]),(12014,.node []),(12026,.node [(13181,.node []),(14189,.node [])]),(12135,.node []),(12139,.node [(14324,.node [])]),(12141,.node [(14262,.node [])]),(12142,.node []),(12199,.node [(14204,.node [])]),(12235,.node [(13693,.node []),(14204,.node [])]),(12238,.node []),(12259,.node [(14204,.node [])]),(12262,.node []),(13181,.node [(16114,.node [])]),(13693,.node []),(13950,.node []),(14070,.node []),(14142,.node []),(14183,.node []),(14187,.node []),(14189,.node [(16114,.node [])]),(14190,.node []),(14204,.node [(16039,.node []),(16099,.node [])]),(14247,.node []),(14262,.node [(14973,.node []),(15981,.node [])]),(14307,.node []),(14310,.node []),(14324,.node [(15979,.node [])]),(14973,.node []),(14974,.node []),(15094,.node []),(15975,.node []),(15979,.node []),(15981,.node []),(15982,.node []),(15994,.node []),(16039,.node []),(16099,.node []),(16102,.node []),(16114,.node [])]
theorem cert21_014 : Common74.tested7 word21_014 [15274, 15702, 15785, 11989, 6003, 13007, 3647, 511] 66 tree21_014 = true := by decide +kernel

def word21_015 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 134, 168, 176, 193, 208]
def tree21_015 : Cert := .node [(6910,.node []),(7902,.node [(10109,.node []),(14141,.node [])]),(8087,.node [(15098,.node [])]),(8091,.node []),(8093,.node [(15098,.node [])]),(8094,.node [(10109,.node [])]),(8117,.node [(15098,.node []),(16090,.node [])]),(8142,.node [(10109,.node []),(11133,.node []),(14141,.node []),(15165,.node [])]),(8156,.node []),(8180,.node [(11995,.node [])]),(10109,.node [(15098,.node []),(15262,.node []),(15286,.node []),(16030,.node []),(16090,.node [])]),(11006,.node []),(11133,.node [(14238,.node [])]),(11995,.node []),(11998,.node [(14141,.node [])]),(14141,.node [(15098,.node []),(16090,.node [])]),(14238,.node []),(15038,.node []),(15098,.node []),(15165,.node []),(15166,.node []),(15262,.node []),(15286,.node []),(16030,.node []),(16090,.node [])]
theorem cert21_015 : Common74.tested7 word21_015 [12202, 15702, 15785, 15061, 6003, 13007, 3647, 511] 66 tree21_015 = true := by decide +kernel

def word21_016 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 134, 176, 176, 193, 200]
def tree21_016 : Cert := .node [(5886,.node []),(6910,.node []),(8091,.node [(13693,.node []),(14076,.node []),(14204,.node []),(14324,.node []),(14717,.node []),(15100,.node []),(15228,.node []),(15348,.node [])]),(8103,.node [(14204,.node []),(15228,.node [])]),(8142,.node [(10109,.node []),(11133,.node []),(14141,.node []),(15165,.node [])]),(8166,.node [(10109,.node [(15259,.node [])]),(11133,.node [(14235,.node [])]),(14141,.node []),(14235,.node []),(15165,.node []),(15259,.node [])]),(9982,.node [(15285,.node [])]),(10109,.node [(15259,.node []),(15262,.node [])]),(11006,.node [(14261,.node [])]),(11133,.node [(14235,.node []),(14238,.node [])]),(11995,.node [(13693,.node []),(14204,.node []),(14324,.node []),(14717,.node []),(15228,.node []),(15348,.node [])]),(13693,.node []),(14013,.node []),(14014,.node []),(14076,.node []),(14141,.node []),(14142,.node []),(14204,.node [(16027,.node []),(16039,.node [])]),(14231,.node []),(14235,.node []),(14237,.node []),(14238,.node []),(14247,.node []),(14261,.node []),(14262,.node []),(14300,.node []),(14324,.node [(16027,.node [])]),(14717,.node []),(15037,.node []),(15038,.node []),(15100,.node []),(15165,.node []),(15166,.node []),(15228,.node [(16027,.node []),(16039,.node [])]),(15255,.node []),(15259,.node []),(15261,.node []),(15262,.node []),(15271,.node []),(15285,.node []),(15286,.node []),(15324,.node []),(15348,.node [(16027,.node [])]),(16027,.node []),(16039,.node [])]
theorem cert21_016 : Common74.tested7 word21_016 [12202, 15702, 15785, 7893, 13171, 13007, 3647, 511] 66 tree21_016 = true := by decide +kernel

def word21_017 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 138, 145, 164, 208, 224]
def tree21_017 : Cert := .node [(7037,.node []),(9982,.node [])]
theorem cert21_017 : Common74.tested7 word21_017 [15274, 15702, 14249, 15573, 11123, 5839, 3647, 511] 66 tree21_017 = true := by decide +kernel

def word21_018 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 138, 145, 176, 196, 224]
def tree21_018 : Cert := .node [(8103,.node []),(8163,.node [(9982,.node [])]),(8177,.node [(9982,.node []),(14014,.node [])]),(9982,.node []),(12238,.node []),(14014,.node []),(15261,.node []),(15595,.node []),(16039,.node []),(16099,.node [])]
theorem cert21_018 : Common74.tested7 word21_018 [15274, 15702, 12201, 15573, 13171, 5839, 3647, 511] 66 tree21_018 = true := by decide +kernel

def word21_019 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 138, 148, 161, 208, 224]
def tree21_019 : Cert := .node [(14231,.node []),(15255,.node []),(15595,.node []),(15723,.node []),(15771,.node []),(15783,.node []),(15819,.node []),(15843,.node []),(16263,.node []),(16275,.node []),(16323,.node [])]
theorem cert21_019 : Common74.tested7 word21_019 [14250, 15702, 15273, 15573, 11123, 5839, 3647, 511] 66 tree21_019 = true := by decide +kernel

def word21_020 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 138, 148, 176, 193, 224]
def tree21_020 : Cert := .node [(8103,.node []),(8153,.node []),(8163,.node []),(8177,.node []),(12249,.node []),(14013,.node []),(14231,.node []),(14237,.node []),(15255,.node []),(15259,.node []),(15261,.node []),(15262,.node []),(15307,.node []),(15310,.node []),(15595,.node []),(15723,.node []),(15771,.node []),(15783,.node []),(15819,.node []),(15843,.node []),(16039,.node []),(16099,.node []),(16263,.node []),(16269,.node []),(16275,.node []),(16281,.node []),(16323,.node []),(16329,.node [])]
theorem cert21_020 : Common74.tested7 word21_020 [12202, 15702, 15273, 15573, 13171, 5839, 3647, 511] 66 tree21_020 = true := by decide +kernel

def word21_021 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 145, 152, 162, 196, 224]
def tree21_021 : Cert := .node [(8117,.node []),(8163,.node [(11006,.node [])]),(8177,.node [(11006,.node []),(15038,.node [])]),(11006,.node []),(12252,.node []),(14261,.node []),(15037,.node []),(15038,.node []),(15083,.node []),(15261,.node []),(15773,.node []),(16053,.node []),(16099,.node []),(16277,.node []),(16284,.node [])]
theorem cert21_021 : Common74.tested7 word21_021 [15786, 14166, 12201, 15061, 14707, 5839, 3647, 511] 66 tree21_021 = true := by decide +kernel

def word21_022 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 145, 152, 164, 194, 224]
def tree21_022 : Cert := .node [(7549,.node [(15086,.node [])]),(13054,.node []),(15086,.node [])]
theorem cert21_022 : Common74.tested7 word21_022 [15786, 12118, 14249, 15061, 14707, 5839, 3647, 511] 66 tree21_022 = true := by decide +kernel

def word21_023 : List Nat := [3, 12, 21, 26, 37, 42, 69, 82, 104, 145, 164, 176, 194, 200]
def tree21_023 : Cert := .node [(8043,.node []),(12011,.node []),(15979,.node [])]
theorem cert21_023 : Common74.tested7 word21_023 [15786, 12118, 15273, 7893, 13683, 13007, 3647, 511] 66 tree21_023 = true := by decide +kernel

def part21_01 : List (List Nat) := [word21_012,word21_013,word21_014,word21_015,word21_016,word21_017,word21_018,word21_019,word21_020,word21_021,word21_022,word21_023]
theorem done21_01 (U : List Nat) (h : U ∈ part21_01) : fastFinish U = false := by
  simp only [part21_01,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert21_012
  · exact Common74.sound _ _ _ _ cert21_013
  · exact Common74.sound _ _ _ _ cert21_014
  · exact Common74.sound _ _ _ _ cert21_015
  · exact Common74.sound _ _ _ _ cert21_016
  · exact Common74.sound _ _ _ _ cert21_017
  · exact Common74.sound _ _ _ _ cert21_018
  · exact Common74.sound _ _ _ _ cert21_019
  · exact Common74.sound _ _ _ _ cert21_020
  · exact Common74.sound _ _ _ _ cert21_021
  · exact Common74.sound _ _ _ _ cert21_022
  · exact Common74.sound _ _ _ _ cert21_023
end Exterior21
#print axioms Exterior21.done21_01
