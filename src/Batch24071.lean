module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1582 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 81, 146, 164, 200, 142, 197]
def tree24_1582 : Cert := .node [(16307,.node []),(16339,.node []),(8115,.node []),(8122,.node [(16199,.node []),(16213,.node [])]),(8147,.node []),(12211,.node []),(12243,.node []),(14259,.node [(16344,.node [])]),(14262,.node [(16217,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]),(14291,.node [(15352,.node []),(16312,.node [])]),(15098,.node [(16205,.node []),(16213,.node [])]),(15283,.node []),(15290,.node [(16205,.node []),(16213,.node [])]),(15315,.node []),(15345,.node [(16182,.node [])]),(15346,.node [(15965,.node []),(16205,.node []),(16213,.node []),(16217,.node [])]),(15352,.node [(16151,.node []),(16167,.node []),(16179,.node []),(16182,.node []),(16199,.node []),(16211,.node []),(16213,.node [])]),(15795,.node []),(15798,.node []),(15827,.node []),(15846,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(15864,.node [(16167,.node [])]),(15965,.node []),(16051,.node []),(16083,.node []),(16151,.node []),(16167,.node [(16344,.node [])]),(16179,.node []),(16182,.node [(16329,.node [])]),(16199,.node [(16312,.node [])]),(16205,.node [(16306,.node [])]),(16211,.node []),(16213,.node []),(16217,.node []),(16275,.node []),(16291,.node []),(16305,.node []),(16306,.node []),(16312,.node []),(16323,.node []),(16329,.node []),(16337,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_1582 : Common74.tested7 word24_1582 [7916, 11614, 3005, 10091, 15515, 15239, 5751, 511] 66 tree24_1582 = true := by decide +kernel

def word24_1583 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 193, 78, 228]
def tree24_1583 : Cert := .node [(13306,.node [(16085,.node []),(16340,.node [])]),(14266,.node [(15860,.node [])]),(15286,.node []),(15334,.node []),(15346,.node [(16085,.node [])]),(15348,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16306,.node []),(16308,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1583 : Common74.tested7 word24_1583 [14060, 11614, 3005, 11883, 14747, 8071, 1911, 4351] 66 tree24_1583 = true := by decide +kernel

def word24_1584 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 193, 102, 204]
def tree24_1584 : Cert := .node [(14266,.node [(15860,.node [])]),(14298,.node [(15348,.node [])]),(14300,.node []),(15348,.node [(15965,.node []),(16058,.node []),(16090,.node [])]),(15860,.node [(16058,.node []),(16090,.node [])]),(15934,.node []),(15965,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16077,.node []),(16078,.node []),(16085,.node []),(16090,.node []),(16092,.node []),(16308,.node []),(16332,.node []),(16340,.node [])]
theorem cert24_1584 : Common74.tested7 word24_1584 [14060, 11614, 3005, 7787, 14747, 12167, 1911, 4351] 66 tree24_1584 = true := by decide +kernel

def word24_1585 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 193, 108, 198]
def tree24_1585 : Cert := .node [(15286,.node []),(15334,.node []),(15338,.node [(16085,.node [])]),(15346,.node [(16085,.node [])]),(15348,.node []),(15850,.node [(16085,.node [])]),(15858,.node [(16085,.node [])]),(15860,.node []),(16054,.node []),(16085,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16330,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1585 : Common74.tested7 word24_1585 [14060, 7518, 3005, 11883, 14747, 12167, 1911, 4351] 66 tree24_1585 = true := by decide +kernel

def word24_1586 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 194, 77, 228]
def tree24_1586 : Cert := .node [(15346,.node []),(15858,.node []),(15860,.node []),(16306,.node []),(16338,.node [])]
theorem cert24_1586 : Common74.tested7 word24_1586 [12012, 13662, 3005, 11883, 14747, 8071, 1911, 4351] 66 tree24_1586 = true := by decide +kernel

def word24_1587 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 194, 108, 197]
def tree24_1587 : Cert := .node [(11770,.node []),(12250,.node []),(15346,.node []),(15737,.node []),(15850,.node []),(15858,.node []),(15860,.node []),(15864,.node []),(16217,.node []),(16306,.node []),(16330,.node []),(16338,.node []),(16344,.node [])]
theorem cert24_1587 : Common74.tested7 word24_1587 [7916, 13662, 3005, 11883, 14747, 12167, 1911, 4351] 66 tree24_1587 = true := by decide +kernel

def word24_1588 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 194, 196, 77]
def tree24_1588 : Cert := .node [(15860,.node [])]
theorem cert24_1588 : Common74.tested7 word24_1588 [7916, 13662, 3005, 7787, 14747, 16263, 1911, 8447] 65 tree24_1588 = true := by decide +kernel

def word24_1589 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 194, 196, 108]
def tree24_1589 : Cert := .node [(15346,.node []),(15858,.node []),(15860,.node [])]
theorem cert24_1589 : Common74.tested7 word24_1589 [16108, 13662, 3005, 7787, 14747, 8071, 1911, 8447] 65 tree24_1589 = true := by decide +kernel

def word24_1590 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 194, 196, 109]
def tree24_1590 : Cert := .node [(15346,.node []),(15858,.node []),(15860,.node [])]
theorem cert24_1590 : Common74.tested7 word24_1590 [7916, 13662, 3005, 7787, 14747, 8071, 1911, 8447] 66 tree24_1590 = true := by decide +kernel

def word24_1591 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 196, 77, 226]
def tree24_1591 : Cert := .node [(14300,.node []),(15324,.node []),(15345,.node []),(15348,.node []),(15829,.node []),(15845,.node []),(15857,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16284,.node []),(16305,.node []),(16308,.node []),(16337,.node []),(16340,.node [])]
theorem cert24_1591 : Common74.tested7 word24_1591 [12012, 7518, 9149, 11883, 14747, 8071, 1911, 4351] 66 tree24_1591 = true := by decide +kernel

def word24_1592 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 196, 78, 225]
def tree24_1592 : Cert := .node [(7162,.node []),(8122,.node []),(15286,.node []),(15334,.node []),(15337,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15829,.node []),(15845,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16297,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1592 : Common74.tested7 word24_1592 [7916, 11614, 9149, 11883, 14747, 8071, 1911, 4351] 66 tree24_1592 = true := by decide +kernel

def word24_1593 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 196, 102, 201]
def tree24_1593 : Cert := .node [(8122,.node []),(15348,.node []),(15860,.node []),(15934,.node []),(16030,.node []),(16054,.node []),(16058,.node []),(16085,.node []),(16308,.node []),(16340,.node [])]
theorem cert24_1593 : Common74.tested7 word24_1593 [7916, 11614, 9149, 7787, 14747, 12167, 1911, 4351] 66 tree24_1593 = true := by decide +kernel

def word24_1594 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 196, 108, 195]
def tree24_1594 : Cert := .node [(11258,.node [(16085,.node [])]),(12218,.node []),(15225,.node [(16054,.node [])]),(15286,.node []),(15334,.node [(16185,.node [])]),(15338,.node [(16085,.node [])]),(15346,.node [(16085,.node [])]),(15348,.node []),(15352,.node [(16054,.node []),(16085,.node [])]),(15858,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16185,.node []),(16188,.node []),(16284,.node []),(16298,.node []),(16306,.node []),(16308,.node []),(16312,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1594 : Common74.tested7 word24_1594 [7916, 7518, 9149, 11883, 14747, 12167, 1911, 4351] 66 tree24_1594 = true := by decide +kernel

def word24_1595 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 196, 200, 102]
def tree24_1595 : Cert := .node [(12218,.node []),(16058,.node [])]
theorem cert24_1595 : Common74.tested7 word24_1595 [16108, 7518, 5053, 11883, 14747, 8071, 1911, 8447] 65 tree24_1595 = true := by decide +kernel

def word24_1596 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 196, 200, 103]
def tree24_1596 : Cert := .node [(11258,.node []),(12218,.node []),(15098,.node []),(16058,.node [])]
theorem cert24_1596 : Common74.tested7 word24_1596 [7916, 7518, 5053, 11883, 14747, 8071, 1911, 8447] 66 tree24_1596 = true := by decide +kernel

def word24_1597 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 200, 102, 197]
def tree24_1597 : Cert := .node [(14266,.node [(15860,.node [])]),(14298,.node []),(14300,.node []),(15860,.node [(16058,.node []),(16090,.node [])]),(15934,.node []),(15965,.node []),(16058,.node []),(16090,.node [])]
theorem cert24_1597 : Common74.tested7 word24_1597 [7916, 11614, 3005, 13931, 14747, 12167, 1911, 4351] 66 tree24_1597 = true := by decide +kernel

def word24_1598 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 224, 77, 198]
def tree24_1598 : Cert := .node [(14300,.node []),(15286,.node []),(15310,.node []),(15334,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15829,.node []),(15845,.node []),(15857,.node []),(15858,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1598 : Common74.tested7 word24_1598 [12012, 7518, 3005, 11883, 14747, 14215, 1911, 4351] 66 tree24_1598 = true := by decide +kernel

def word24_1599 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 148, 224, 78, 197]
def tree24_1599 : Cert := .node [(13306,.node [(16085,.node [])]),(13818,.node [(16085,.node [])]),(14266,.node []),(14298,.node []),(14300,.node []),(15286,.node []),(15334,.node []),(15345,.node []),(15346,.node [(16085,.node [])]),(15348,.node []),(15829,.node []),(15845,.node []),(15857,.node [(16054,.node [])]),(15858,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16305,.node []),(16306,.node []),(16308,.node []),(16337,.node []),(16338,.node []),(16340,.node [])]
theorem cert24_1599 : Common74.tested7 word24_1599 [7916, 11614, 3005, 11883, 14747, 14215, 1911, 4351] 66 tree24_1599 = true := by decide +kernel

def word24_1600 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 193, 78, 212]
def tree24_1600 : Cert := .node [(13306,.node []),(15098,.node []),(15214,.node []),(15286,.node []),(15310,.node []),(15334,.node []),(15338,.node []),(15346,.node []),(15348,.node []),(15846,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16294,.node []),(16308,.node []),(16326,.node []),(16340,.node [])]
theorem cert24_1600 : Common74.tested7 word24_1600 [14060, 11614, 3005, 11883, 7579, 15239, 1911, 4351] 66 tree24_1600 = true := by decide +kernel

def word24_1601 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 193, 86, 204]
def tree24_1601 : Cert := .node [(13775,.node []),(14031,.node []),(14251,.node [(15860,.node [])]),(14283,.node [(15860,.node [])]),(14286,.node []),(14300,.node []),(15055,.node []),(15348,.node []),(15860,.node []),(15965,.node []),(16023,.node []),(16039,.node []),(16051,.node []),(16054,.node []),(16071,.node []),(16077,.node []),(16083,.node []),(16085,.node []),(16092,.node []),(16308,.node []),(16332,.node []),(16340,.node [])]
theorem cert24_1601 : Common74.tested7 word24_1601 [14060, 11614, 3005, 7787, 11675, 15239, 1911, 4351] 66 tree24_1601 = true := by decide +kernel

def word24_1602 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 193, 92, 198]
def tree24_1602 : Cert := .node [(13306,.node []),(14251,.node [(15860,.node [])]),(14283,.node [(15860,.node [])]),(15098,.node []),(15286,.node []),(15334,.node []),(15338,.node []),(15346,.node []),(15348,.node []),(15846,.node []),(15860,.node []),(16054,.node []),(16085,.node []),(16294,.node []),(16308,.node []),(16326,.node []),(16340,.node [])]
theorem cert24_1602 : Common74.tested7 word24_1602 [14060, 7518, 3005, 11883, 11675, 15239, 1911, 4351] 66 tree24_1602 = true := by decide +kernel

def word24_1603 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 193, 208, 78]
def tree24_1603 : Cert := .node [(15346,.node [])]
theorem cert24_1603 : Common74.tested7 word24_1603 [14060, 7518, 7101, 7787, 11675, 15239, 1911, 8447] 65 tree24_1603 = true := by decide +kernel

def word24_1604 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 194, 77, 212]
def tree24_1604 : Cert := .node [(15346,.node []),(15663,.node []),(15846,.node []),(15860,.node [])]
theorem cert24_1604 : Common74.tested7 word24_1604 [12012, 13662, 3005, 11883, 7579, 15239, 1911, 4351] 66 tree24_1604 = true := by decide +kernel

def word24_1605 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 194, 85, 204]
def tree24_1605 : Cert := .node [(14251,.node [(15860,.node []),(15965,.node [])]),(14300,.node [(15346,.node []),(16051,.node []),(16083,.node [])]),(15346,.node [(15709,.node []),(15725,.node []),(15737,.node []),(15740,.node []),(15965,.node []),(16217,.node []),(16220,.node [])]),(15663,.node []),(15709,.node [(16051,.node []),(16083,.node [])]),(15725,.node [(16051,.node []),(16083,.node [])]),(15737,.node [(16051,.node []),(16083,.node [])]),(15740,.node [(16051,.node []),(16083,.node [])]),(15836,.node []),(15846,.node [(16217,.node [])]),(15860,.node [(15903,.node [])]),(15864,.node []),(15903,.node []),(15965,.node []),(16051,.node [(16220,.node [])]),(16083,.node []),(16217,.node []),(16220,.node []),(16344,.node [])]
theorem cert24_1605 : Common74.tested7 word24_1605 [12012, 13662, 3005, 7787, 11675, 15239, 1911, 4351] 66 tree24_1605 = true := by decide +kernel

def word24_1606 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 194, 92, 197]
def tree24_1606 : Cert := .node [(13306,.node []),(14842,.node []),(15322,.node []),(15346,.node [(15737,.node []),(16217,.node [])]),(15737,.node []),(15846,.node [(16217,.node [])]),(15860,.node []),(15864,.node []),(16217,.node []),(16344,.node [])]
theorem cert24_1606 : Common74.tested7 word24_1606 [7916, 13662, 3005, 11883, 11675, 15239, 1911, 4351] 66 tree24_1606 = true := by decide +kernel

def word24_1607 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 200, 85, 198]
def tree24_1607 : Cert := .node [(14251,.node [(15860,.node [])]),(14300,.node [(15346,.node []),(15663,.node []),(16051,.node [])]),(15346,.node [(15725,.node []),(15965,.node [])]),(15663,.node []),(15725,.node [(16051,.node []),(16083,.node [])]),(15846,.node [(15931,.node [])]),(15860,.node [(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(16171,.node [])]),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15965,.node []),(16043,.node []),(16051,.node []),(16058,.node []),(16083,.node []),(16171,.node []),(16174,.node []),(16298,.node [])]
theorem cert24_1607 : Common74.tested7 word24_1607 [12012, 7518, 3005, 13931, 11675, 15239, 1911, 4351] 66 tree24_1607 = true := by decide +kernel

def word24_1608 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 200, 86, 197]
def tree24_1608 : Cert := .node [(14300,.node [(16051,.node [])]),(15860,.node []),(15965,.node []),(16051,.node []),(16083,.node [])]
theorem cert24_1608 : Common74.tested7 word24_1608 [7916, 11614, 3005, 13931, 11675, 15239, 1911, 4351] 66 tree24_1608 = true := by decide +kernel

def word24_1609 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 208, 77, 198]
def tree24_1609 : Cert := .node [(14286,.node []),(14300,.node []),(15345,.node []),(15346,.node []),(15663,.node []),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1609 : Common74.tested7 word24_1609 [12012, 7518, 3005, 11883, 13723, 15239, 1911, 4351] 66 tree24_1609 = true := by decide +kernel

def word24_1610 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 164, 208, 78, 197]
def tree24_1610 : Cert := .node [(13306,.node []),(14300,.node []),(14842,.node []),(15195,.node [(15860,.node [])]),(15322,.node []),(15345,.node []),(15346,.node []),(15829,.node []),(15845,.node []),(15846,.node []),(15857,.node []),(15860,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1610 : Common74.tested7 word24_1610 [7916, 11614, 3005, 11883, 13723, 15239, 1911, 4351] 66 tree24_1610 = true := by decide +kernel

def word24_1611 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 137, 146, 194, 196, 77, 180]
def tree24_1611 : Cert := .node [(15860,.node [])]
theorem cert24_1611 : Common74.tested7 word24_1611 [12012, 14686, 1981, 11883, 7579, 8071, 9079, 4351] 66 tree24_1611 = true := by decide +kernel

def part24_071 : List (List Nat) := [word24_1582,word24_1583,word24_1584,word24_1585,word24_1586,word24_1587,word24_1588,word24_1589,word24_1590,word24_1591,word24_1592,word24_1593,word24_1594,word24_1595,word24_1596,word24_1597,word24_1598,word24_1599,word24_1600,word24_1601,word24_1602,word24_1603,word24_1604,word24_1605,word24_1606,word24_1607,word24_1608,word24_1609,word24_1610,word24_1611]
theorem done24_071 (U : List Nat) (h : U ∈ part24_071) : fastFinish U = false := by
  simp only [part24_071,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1582
  · exact Common74.sound _ _ _ _ cert24_1583
  · exact Common74.sound _ _ _ _ cert24_1584
  · exact Common74.sound _ _ _ _ cert24_1585
  · exact Common74.sound _ _ _ _ cert24_1586
  · exact Common74.sound _ _ _ _ cert24_1587
  · exact Common74.sound _ _ _ _ cert24_1588
  · exact Common74.sound _ _ _ _ cert24_1589
  · exact Common74.sound _ _ _ _ cert24_1590
  · exact Common74.sound _ _ _ _ cert24_1591
  · exact Common74.sound _ _ _ _ cert24_1592
  · exact Common74.sound _ _ _ _ cert24_1593
  · exact Common74.sound _ _ _ _ cert24_1594
  · exact Common74.sound _ _ _ _ cert24_1595
  · exact Common74.sound _ _ _ _ cert24_1596
  · exact Common74.sound _ _ _ _ cert24_1597
  · exact Common74.sound _ _ _ _ cert24_1598
  · exact Common74.sound _ _ _ _ cert24_1599
  · exact Common74.sound _ _ _ _ cert24_1600
  · exact Common74.sound _ _ _ _ cert24_1601
  · exact Common74.sound _ _ _ _ cert24_1602
  · exact Common74.sound _ _ _ _ cert24_1603
  · exact Common74.sound _ _ _ _ cert24_1604
  · exact Common74.sound _ _ _ _ cert24_1605
  · exact Common74.sound _ _ _ _ cert24_1606
  · exact Common74.sound _ _ _ _ cert24_1607
  · exact Common74.sound _ _ _ _ cert24_1608
  · exact Common74.sound _ _ _ _ cert24_1609
  · exact Common74.sound _ _ _ _ cert24_1610
  · exact Common74.sound _ _ _ _ cert24_1611
end Phase75
#print axioms Phase75.done24_071
