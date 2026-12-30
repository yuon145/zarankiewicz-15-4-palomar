module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_1868 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 78, 209]
def tree24_1868 : Cert := .node [(15354,.node []),(7162,.node [(14127,.node [])]),(11258,.node [(15857,.node [])]),(13306,.node []),(14127,.node [(14842,.node []),(15322,.node []),(15346,.node []),(15857,.node []),(16092,.node [])]),(14842,.node []),(15098,.node []),(15166,.node [(15857,.node [])]),(15214,.node [(15857,.node [])]),(15226,.node [(15857,.node [])]),(15228,.node [(15857,.node [])]),(15262,.node []),(15286,.node [(15737,.node [])]),(15290,.node []),(15310,.node []),(15322,.node []),(15324,.node []),(15334,.node [(15737,.node [])]),(15338,.node []),(15346,.node [(15737,.node [])]),(15348,.node [(15737,.node [])]),(15352,.node []),(15737,.node [(16054,.node []),(16294,.node [])]),(15849,.node [(16054,.node [])]),(15857,.node [(16054,.node [])]),(15864,.node [(16054,.node [])]),(16054,.node []),(16092,.node []),(16188,.node []),(16284,.node []),(16294,.node []),(16308,.node []),(16312,.node []),(16344,.node [])]
theorem cert24_1868 : Common74.tested7 word24_1868 [6124, 11614, 10941, 11883, 7579, 15239, 1911, 4351] 66 tree24_1868 = true := by decide +kernel

def word24_1869 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 83, 204]
def tree24_1869 : Cert := .node [(7162,.node []),(13306,.node []),(15098,.node []),(15228,.node []),(15324,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(16054,.node []),(16092,.node []),(16308,.node [])]
theorem cert24_1869 : Common74.tested7 word24_1869 [10220, 11614, 6845, 7787, 11675, 15239, 1911, 4351] 66 tree24_1869 = true := by decide +kernel

def word24_1870 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 85, 202]
def tree24_1870 : Cert := .node [(8103,.node [(15352,.node []),(15737,.node []),(15864,.node []),(16344,.node [])]),(11258,.node []),(14127,.node [(15346,.node [])]),(14251,.node [(15197,.node []),(15965,.node [])]),(15135,.node []),(15151,.node [(15864,.node []),(16344,.node [])]),(15163,.node []),(15166,.node []),(15197,.node [(15346,.node [])]),(15213,.node []),(15225,.node []),(15228,.node []),(15290,.node []),(15346,.node [(15737,.node []),(15965,.node []),(16157,.node []),(16173,.node []),(16185,.node []),(16188,.node []),(16217,.node [])]),(15352,.node [(16167,.node [])]),(15737,.node []),(15864,.node [(16167,.node [])]),(15965,.node []),(16157,.node []),(16167,.node [(16344,.node [])]),(16173,.node []),(16185,.node []),(16188,.node []),(16217,.node []),(16312,.node []),(16344,.node [])]
theorem cert24_1870 : Common74.tested7 word24_1870 [10220, 7518, 10941, 7787, 11675, 15239, 1911, 4351] 66 tree24_1870 = true := by decide +kernel

def word24_1871 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 86, 201]
def tree24_1871 : Cert := .node [(7119,.node []),(8103,.node []),(13263,.node []),(14031,.node []),(14127,.node []),(14223,.node []),(14247,.node []),(14251,.node []),(14283,.node [(16054,.node [])]),(15348,.node []),(16054,.node []),(16173,.node []),(16308,.node [])]
theorem cert24_1871 : Common74.tested7 word24_1871 [6124, 11614, 10941, 7787, 11675, 15239, 1911, 4351] 66 tree24_1871 = true := by decide +kernel

def word24_1872 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 89, 198]
def tree24_1872 : Cert := .node [(15354,.node []),(7162,.node [(14127,.node [])]),(11258,.node []),(13306,.node []),(14127,.node [(14842,.node []),(15322,.node []),(15345,.node []),(15346,.node []),(15857,.node []),(16337,.node [])]),(14251,.node []),(14283,.node [(16054,.node [])]),(14842,.node [(16173,.node [])]),(15098,.node []),(15213,.node []),(15214,.node [(15857,.node []),(16305,.node []),(16337,.node [])]),(15225,.node [(15286,.node []),(16054,.node []),(16294,.node []),(16308,.node [])]),(15226,.node [(15857,.node []),(16305,.node []),(16308,.node []),(16337,.node [])]),(15286,.node [(15737,.node []),(16185,.node []),(16217,.node [])]),(15290,.node []),(15310,.node [(15737,.node []),(16185,.node [])]),(15322,.node [(16173,.node [])]),(15334,.node [(15737,.node []),(16185,.node []),(16217,.node [])]),(15337,.node []),(15338,.node []),(15345,.node []),(15346,.node [(15737,.node []),(16173,.node []),(16185,.node []),(16217,.node [])]),(15348,.node [(15737,.node []),(16185,.node []),(16217,.node [])]),(15352,.node []),(15737,.node [(16054,.node []),(16294,.node [])]),(15849,.node [(16054,.node [])]),(15857,.node []),(15864,.node []),(16054,.node [(16217,.node [])]),(16173,.node []),(16185,.node []),(16217,.node [(16294,.node [])]),(16294,.node []),(16297,.node []),(16305,.node []),(16308,.node []),(16312,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1872 : Common74.tested7 word24_1872 [10220, 7518, 6845, 11883, 11675, 15239, 1911, 4351] 66 tree24_1872 = true := by decide +kernel

def word24_1873 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 200, 83]
def tree24_1873 : Cert := .node [(11258,.node []),(13306,.node [])]
theorem cert24_1873 : Common74.tested7 word24_1873 [6124, 7518, 15037, 11883, 7579, 15239, 1911, 8447] 65 tree24_1873 = true := by decide +kernel

def word24_1874 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 200, 85]
def tree24_1874 : Cert := .node [(12199,.node []),(15213,.node [])]
theorem cert24_1874 : Common74.tested7 word24_1874 [6124, 15710, 6845, 11883, 7579, 15239, 1911, 8447] 65 tree24_1874 = true := by decide +kernel

def word24_1875 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 200, 86]
def tree24_1875 : Cert := .node [(11215,.node []),(12199,.node [])]
theorem cert24_1875 : Common74.tested7 word24_1875 [14316, 7518, 6845, 11883, 7579, 15239, 1911, 8447] 65 tree24_1875 = true := by decide +kernel

def word24_1876 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 200, 87]
def tree24_1876 : Cert := .node [(11215,.node []),(11258,.node []),(12199,.node [(13306,.node [])]),(13306,.node []),(15213,.node [])]
theorem cert24_1876 : Common74.tested7 word24_1876 [6124, 7518, 6845, 11883, 7579, 15239, 1911, 8447] 66 tree24_1876 = true := by decide +kernel

def word24_1877 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 208, 77]
def tree24_1877 : Cert := .node [(15857,.node [])]
theorem cert24_1877 : Common74.tested7 word24_1877 [6124, 15710, 6845, 7787, 11675, 15239, 1911, 8447] 65 tree24_1877 = true := by decide +kernel

def word24_1878 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 208, 78]
def tree24_1878 : Cert := .node [(11258,.node []),(14842,.node []),(15322,.node []),(15346,.node []),(15857,.node [])]
theorem cert24_1878 : Common74.tested7 word24_1878 [14316, 7518, 6845, 7787, 11675, 15239, 1911, 8447] 65 tree24_1878 = true := by decide +kernel

def word24_1879 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 193, 208, 79]
def tree24_1879 : Cert := .node [(11258,.node []),(14842,.node []),(15322,.node []),(15346,.node []),(15857,.node [])]
theorem cert24_1879 : Common74.tested7 word24_1879 [6124, 7518, 6845, 7787, 11675, 15239, 1911, 8447] 66 tree24_1879 = true := by decide +kernel

def word24_1880 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 194, 77, 209]
def tree24_1880 : Cert := .node [(14127,.node [(15857,.node [])]),(15346,.node [(15737,.node [])]),(15663,.node []),(15737,.node []),(15849,.node []),(15850,.node []),(15857,.node []),(15864,.node []),(16330,.node []),(16344,.node [])]
theorem cert24_1880 : Common74.tested7 word24_1880 [4076, 13662, 10941, 11883, 7579, 15239, 1911, 4351] 66 tree24_1880 = true := by decide +kernel

def word24_1881 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 194, 85, 201]
def tree24_1881 : Cert := .node [(14127,.node []),(14223,.node []),(14247,.node [(15737,.node []),(15864,.node []),(16217,.node []),(16344,.node [])]),(14251,.node [(15197,.node []),(15965,.node [])]),(15135,.node []),(15197,.node [(15346,.node [])]),(15346,.node [(15737,.node []),(15965,.node []),(16157,.node []),(16217,.node [])]),(15663,.node []),(15737,.node []),(15864,.node [(16167,.node [])]),(15903,.node []),(15965,.node []),(16143,.node []),(16157,.node []),(16167,.node [(16344,.node [])]),(16217,.node []),(16344,.node [])]
theorem cert24_1881 : Common74.tested7 word24_1881 [4076, 13662, 10941, 7787, 11675, 15239, 1911, 4351] 66 tree24_1881 = true := by decide +kernel

def word24_1882 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 194, 89, 197]
def tree24_1882 : Cert := .node [(8139,.node []),(13306,.node [(16329,.node []),(16337,.node [])]),(14842,.node []),(15322,.node []),(15345,.node []),(15346,.node [(15737,.node []),(16217,.node [])]),(15737,.node []),(15849,.node []),(15857,.node []),(15864,.node []),(16217,.node []),(16305,.node []),(16329,.node []),(16337,.node []),(16344,.node [])]
theorem cert24_1882 : Common74.tested7 word24_1882 [4076, 13662, 6845, 11883, 11675, 15239, 1911, 4351] 66 tree24_1882 = true := by decide +kernel

def word24_1883 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 200, 83, 197]
def tree24_1883 : Cert := .node [(7162,.node [(15965,.node [])]),(13306,.node [(15965,.node []),(16337,.node [])]),(15098,.node []),(15197,.node []),(15228,.node [(16051,.node []),(16083,.node [])]),(15345,.node []),(15352,.node []),(15857,.node []),(15965,.node []),(16051,.node []),(16083,.node []),(16305,.node []),(16337,.node [])]
theorem cert24_1883 : Common74.tested7 word24_1883 [4076, 11614, 6845, 13931, 11675, 15239, 1911, 4351] 66 tree24_1883 = true := by decide +kernel

def word24_1884 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 200, 85, 195]
def tree24_1884 : Cert := .node [(11258,.node []),(14127,.node []),(14223,.node [(15228,.node []),(15352,.node [])]),(14247,.node [(15352,.node [])]),(14251,.node []),(15135,.node []),(15151,.node []),(15163,.node []),(15166,.node []),(15197,.node [(15346,.node [])]),(15213,.node []),(15225,.node []),(15228,.node []),(15290,.node []),(15346,.node [(15965,.node [])]),(15352,.node [(16167,.node [])]),(15903,.node []),(15919,.node []),(15931,.node []),(15934,.node []),(15965,.node []),(16058,.node []),(16167,.node [])]
theorem cert24_1884 : Common74.tested7 word24_1884 [4076, 7518, 10941, 13931, 11675, 15239, 1911, 4351] 66 tree24_1884 = true := by decide +kernel

def word24_1885 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 164, 208, 77, 195]
def tree24_1885 : Cert := .node [(14127,.node []),(15346,.node []),(15663,.node []),(15857,.node [])]
theorem cert24_1885 : Common74.tested7 word24_1885 [4076, 7518, 10941, 11883, 13723, 15239, 1911, 4351] 66 tree24_1885 = true := by decide +kernel

def word24_1886 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 168, 193, 85, 198]
def tree24_1886 : Cert := .node [(16361,.node []),(16369,.node []),(8079,.node [(14201,.node []),(14321,.node []),(15352,.node []),(16368,.node [])]),(8107,.node [(15324,.node []),(15348,.node [])]),(8169,.node [(15262,.node []),(15286,.node [])]),(8177,.node [(14223,.node []),(15166,.node []),(15262,.node []),(15286,.node []),(15290,.node []),(15324,.node []),(16270,.node [])]),(11258,.node [(16085,.node [])]),(12265,.node []),(12266,.node [(16085,.node [])]),(12273,.node [(15166,.node [])]),(14201,.node [(15262,.node []),(15286,.node [])]),(14223,.node []),(14251,.node []),(14313,.node []),(14321,.node [(15166,.node [])]),(14328,.node [(16085,.node [])]),(15166,.node [(15849,.node []),(15857,.node [])]),(15197,.node []),(15213,.node []),(15225,.node []),(15228,.node [(15857,.node [])]),(15262,.node []),(15286,.node []),(15290,.node []),(15309,.node []),(15317,.node []),(15324,.node []),(15333,.node []),(15334,.node []),(15337,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15849,.node [(16114,.node [])]),(15857,.node []),(16077,.node []),(16085,.node []),(16105,.node []),(16113,.node []),(16114,.node []),(16233,.node []),(16241,.node []),(16269,.node []),(16270,.node []),(16277,.node []),(16297,.node []),(16298,.node []),(16305,.node []),(16329,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_1886 : Common74.tested7 word24_1886 [10220, 7518, 3773, 14955, 11675, 15239, 1911, 4351] 66 tree24_1886 = true := by decide +kernel

def word24_1887 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 168, 194, 85, 197]
def tree24_1887 : Cert := .node [(16369,.node []),(8177,.node [(14223,.node [])]),(12273,.node []),(14201,.node []),(14223,.node [(16368,.node [])]),(14251,.node []),(14313,.node []),(14321,.node []),(14328,.node []),(15197,.node []),(15345,.node []),(15346,.node [(15737,.node [])]),(15737,.node [(16114,.node [])]),(15857,.node []),(15965,.node []),(16113,.node []),(16114,.node []),(16157,.node []),(16217,.node []),(16241,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1887 : Common74.tested7 word24_1887 [4076, 13662, 3773, 14955, 11675, 15239, 1911, 4351] 66 tree24_1887 = true := by decide +kernel

def word24_1888 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 168, 194, 196, 85]
def tree24_1888 : Cert := .node [(12273,.node []),(14321,.node []),(15197,.node []),(15965,.node []),(16113,.node []),(16114,.node []),(16241,.node [])]
theorem cert24_1888 : Common74.tested7 word24_1888 [8172, 13662, 3773, 14955, 7579, 15239, 1911, 8447] 65 tree24_1888 = true := by decide +kernel

def word24_1889 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 168, 196, 85, 195]
def tree24_1889 : Cert := .node [(16369,.node []),(8177,.node [(14223,.node []),(15166,.node []),(16030,.node []),(16092,.node [])]),(11258,.node [(16085,.node [])]),(12026,.node [(15317,.node [])]),(12273,.node [(15166,.node [])]),(14201,.node [(15262,.node []),(15286,.node [])]),(14223,.node [(15228,.node []),(15352,.node []),(16368,.node [])]),(14251,.node [(15324,.node []),(15348,.node [])]),(14313,.node [(15262,.node []),(15286,.node []),(15324,.node [])]),(14321,.node [(15166,.node []),(15262,.node []),(15286,.node []),(15290,.node []),(15324,.node [])]),(14328,.node [(15286,.node []),(15309,.node []),(15317,.node [])]),(15166,.node [(15857,.node [])]),(15197,.node []),(15213,.node []),(15225,.node []),(15228,.node [(15857,.node [])]),(15262,.node []),(15286,.node []),(15290,.node []),(15309,.node []),(15317,.node []),(15324,.node []),(15333,.node []),(15334,.node []),(15337,.node []),(15345,.node []),(15346,.node []),(15348,.node []),(15352,.node []),(15857,.node []),(15965,.node []),(15993,.node []),(16030,.node []),(16058,.node []),(16077,.node []),(16085,.node []),(16092,.node []),(16105,.node []),(16113,.node []),(16114,.node []),(16120,.node []),(16241,.node []),(16277,.node []),(16305,.node []),(16337,.node []),(16353,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1889 : Common74.tested7 word24_1889 [4076, 7518, 9917, 14955, 11675, 15239, 1911, 4351] 66 tree24_1889 = true := by decide +kernel

def word24_1890 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 193, 200, 85, 166]
def tree24_1890 : Cert := .node [(8045,.node [(15283,.node []),(15315,.node [])]),(10191,.node []),(14111,.node []),(14127,.node []),(14139,.node [(15860,.node [])]),(14142,.node []),(14173,.node [(15275,.node []),(15290,.node [])]),(14223,.node []),(14231,.node []),(14238,.node []),(14247,.node []),(14251,.node [(15197,.node []),(15860,.node [])]),(14259,.node [(14300,.node []),(15725,.node []),(15860,.node [])]),(14262,.node []),(14266,.node [(14293,.node []),(15197,.node []),(15725,.node []),(15860,.node []),(16205,.node []),(16213,.node [])]),(14279,.node [(15290,.node [])]),(14285,.node [(15163,.node []),(15283,.node [])]),(14291,.node [(15725,.node []),(15860,.node [])]),(14293,.node [(15275,.node []),(15290,.node [])]),(14300,.node [(15163,.node []),(15283,.node []),(15919,.node [])]),(15135,.node []),(15151,.node []),(15163,.node [(15860,.node [])]),(15166,.node []),(15197,.node []),(15275,.node [(16213,.node [])]),(15283,.node [(15725,.node []),(16205,.node [])]),(15290,.node [(16213,.node [])]),(15315,.node [(15725,.node []),(16173,.node [])]),(15725,.node []),(15860,.node []),(15919,.node []),(16173,.node []),(16205,.node []),(16213,.node [])]
theorem cert24_1890 : Common74.tested7 word24_1890 [11244, 7518, 3773, 13931, 11675, 8071, 9079, 4351] 66 tree24_1890 = true := by decide +kernel

def word24_1891 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 193, 200, 86, 165]
def tree24_1891 : Cert := .node [(6095,.node []),(12141,.node []),(13263,.node []),(14173,.node [(15275,.node []),(16114,.node [])]),(14247,.node []),(14279,.node []),(14285,.node [(16114,.node [])]),(14293,.node [(16114,.node [])]),(14300,.node [(16114,.node [])]),(14309,.node []),(14310,.node []),(14321,.node [(14799,.node [])]),(14324,.node []),(14799,.node [(16114,.node []),(16241,.node [])]),(15151,.node []),(15183,.node []),(15197,.node [(16114,.node [])]),(15275,.node []),(15307,.node []),(15345,.node []),(15860,.node []),(16114,.node [(16173,.node []),(16205,.node [])]),(16173,.node []),(16205,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16368,.node [])]
theorem cert24_1891 : Common74.tested7 word24_1891 [7148, 11614, 3773, 13931, 11675, 8071, 9079, 4351] 66 tree24_1891 = true := by decide +kernel

def word24_1892 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 193, 200, 102, 149]
def tree24_1892 : Cert := .node [(10234,.node []),(11258,.node [(14285,.node [])]),(12141,.node []),(14173,.node [(15290,.node []),(16114,.node [])]),(14266,.node [(14293,.node []),(14309,.node []),(14321,.node []),(14324,.node []),(15197,.node []),(15345,.node []),(15860,.node []),(16205,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16368,.node [])]),(14285,.node [(14322,.node []),(15346,.node []),(16114,.node []),(16368,.node [])]),(14293,.node [(15290,.node []),(16114,.node [])]),(14298,.node [(14309,.node []),(16173,.node []),(16229,.node [])]),(14300,.node [(16114,.node [])]),(14309,.node [(15290,.node []),(15322,.node [])]),(14321,.node [(15290,.node [])]),(14322,.node [(16173,.node []),(16205,.node [])]),(14324,.node [(15290,.node [])]),(15197,.node [(16114,.node [])]),(15290,.node [(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node [])]),(15322,.node [(16229,.node [])]),(15345,.node []),(15346,.node [(16173,.node []),(16205,.node [])]),(15860,.node []),(16114,.node [(16173,.node []),(16205,.node []),(16213,.node [])]),(16173,.node []),(16205,.node []),(16213,.node []),(16229,.node []),(16241,.node []),(16244,.node []),(16368,.node [])]
theorem cert24_1892 : Common74.tested7 word24_1892 [7148, 11614, 3773, 13931, 7579, 12167, 9079, 4351] 66 tree24_1892 = true := by decide +kernel

def word24_1893 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 193, 208, 77, 166]
def tree24_1893 : Cert := .node [(10191,.node []),(11727,.node []),(11770,.node [(14293,.node []),(15829,.node [])]),(12250,.node [(15829,.node []),(15845,.node []),(15857,.node []),(15860,.node [])]),(14173,.node []),(14285,.node []),(14293,.node []),(14300,.node []),(15183,.node [(15857,.node [])]),(15197,.node []),(15709,.node []),(15725,.node []),(15737,.node []),(15740,.node []),(15821,.node []),(15829,.node []),(15836,.node []),(15845,.node []),(15849,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(16220,.node []),(16344,.node [])]
theorem cert24_1893 : Common74.tested7 word24_1893 [11244, 7518, 3773, 11883, 13723, 8071, 9079, 4351] 66 tree24_1893 = true := by decide +kernel

def word24_1894 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 193, 208, 78, 165]
def tree24_1894 : Cert := .node [(6138,.node [(15183,.node []),(15197,.node [])]),(7674,.node [(16244,.node [])]),(8154,.node [(14189,.node [])]),(8178,.node [(14173,.node []),(15709,.node []),(15725,.node []),(15737,.node []),(15740,.node [])]),(14173,.node [(16114,.node []),(16354,.node [])]),(14189,.node []),(14201,.node [(15846,.node [])]),(14204,.node []),(14285,.node [(16114,.node [])]),(14293,.node [(16114,.node [])]),(14300,.node [(16114,.node [])]),(14309,.node []),(14310,.node [(15737,.node [])]),(14313,.node []),(14321,.node []),(14324,.node []),(14328,.node [(15183,.node [])]),(15183,.node [(15857,.node [])]),(15197,.node [(16114,.node [])]),(15345,.node []),(15709,.node []),(15725,.node []),(15737,.node []),(15740,.node []),(15821,.node []),(15829,.node []),(15836,.node []),(15845,.node []),(15846,.node []),(15849,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(16114,.node []),(16220,.node []),(16230,.node []),(16244,.node []),(16344,.node []),(16354,.node []),(16368,.node [])]
theorem cert24_1894 : Common74.tested7 word24_1894 [7148, 11614, 3773, 11883, 13723, 8071, 9079, 4351] 66 tree24_1894 = true := by decide +kernel

def word24_1895 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 194, 196, 77, 177]
def tree24_1895 : Cert := .node [(16221,.node []),(8029,.node [(14322,.node [])]),(11215,.node []),(11258,.node []),(12125,.node []),(14159,.node [(15352,.node [])]),(14173,.node [(16114,.node [])]),(14322,.node [(15309,.node []),(15725,.node []),(15965,.node []),(16157,.node []),(16205,.node [])]),(15197,.node [(16114,.node [])]),(15228,.node []),(15309,.node [(16114,.node [])]),(15317,.node [(16114,.node [])]),(15324,.node [(16114,.node [])]),(15348,.node []),(15352,.node []),(15709,.node [(16114,.node [])]),(15725,.node []),(15737,.node []),(15740,.node []),(15965,.node []),(16114,.node [(16157,.node [])]),(16157,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16220,.node []),(16244,.node [])]
theorem cert24_1895 : Common74.tested7 word24_1895 [4076, 14686, 9917, 11883, 7579, 8071, 9079, 4351] 66 tree24_1895 = true := by decide +kernel

def word24_1896 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 194, 196, 85, 169]
def tree24_1896 : Cert := .node [(16221,.node []),(8029,.node []),(11215,.node [(14321,.node []),(16113,.node []),(16114,.node []),(16241,.node [])]),(12125,.node []),(14173,.node [(15275,.node []),(16114,.node [])]),(14321,.node [(15247,.node []),(15303,.node []),(15309,.node [])]),(15151,.node []),(15197,.node [(16114,.node [])]),(15213,.node []),(15225,.node []),(15228,.node []),(15247,.node []),(15271,.node [(15737,.node [])]),(15275,.node [(16244,.node [])]),(15303,.node [(15737,.node [])]),(15309,.node [(16114,.node [])]),(15317,.node [(16114,.node [])]),(15324,.node [(16113,.node []),(16114,.node [])]),(15333,.node []),(15334,.node [(15737,.node []),(15965,.node []),(16217,.node [])]),(15337,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15709,.node [(16114,.node [])]),(15725,.node []),(15737,.node []),(15740,.node []),(15965,.node []),(16113,.node []),(16114,.node []),(16157,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16220,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1896 : Common74.tested7 word24_1896 [4076, 14686, 9917, 7787, 11675, 8071, 9079, 4351] 66 tree24_1896 = true := by decide +kernel

def word24_1897 : List Nat := [3, 5, 24, 96, 41, 50, 52, 74, 140, 146, 194, 196, 89, 165]
def tree24_1897 : Cert := .node [(7162,.node [(16213,.node [])]),(12125,.node []),(14159,.node [(15352,.node [])]),(14283,.node [(15348,.node []),(15352,.node []),(16244,.node [])]),(14321,.node []),(15213,.node []),(15225,.node []),(15334,.node [(15737,.node []),(16217,.node [])]),(15337,.node []),(15345,.node []),(15348,.node []),(15352,.node []),(15725,.node []),(15737,.node []),(16113,.node []),(16114,.node []),(16205,.node []),(16213,.node []),(16217,.node []),(16229,.node []),(16230,.node []),(16241,.node []),(16244,.node [])]
theorem cert24_1897 : Common74.tested7 word24_1897 [4076, 14686, 5821, 11883, 11675, 8071, 9079, 4351] 66 tree24_1897 = true := by decide +kernel

def part24_082 : List (List Nat) := [word24_1868,word24_1869,word24_1870,word24_1871,word24_1872,word24_1873,word24_1874,word24_1875,word24_1876,word24_1877,word24_1878,word24_1879,word24_1880,word24_1881,word24_1882,word24_1883,word24_1884,word24_1885,word24_1886,word24_1887,word24_1888,word24_1889,word24_1890,word24_1891,word24_1892,word24_1893,word24_1894,word24_1895,word24_1896,word24_1897]
theorem done24_082 (U : List Nat) (h : U ∈ part24_082) : fastFinish U = false := by
  simp only [part24_082,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_1868
  · exact Common74.sound _ _ _ _ cert24_1869
  · exact Common74.sound _ _ _ _ cert24_1870
  · exact Common74.sound _ _ _ _ cert24_1871
  · exact Common74.sound _ _ _ _ cert24_1872
  · exact Common74.sound _ _ _ _ cert24_1873
  · exact Common74.sound _ _ _ _ cert24_1874
  · exact Common74.sound _ _ _ _ cert24_1875
  · exact Common74.sound _ _ _ _ cert24_1876
  · exact Common74.sound _ _ _ _ cert24_1877
  · exact Common74.sound _ _ _ _ cert24_1878
  · exact Common74.sound _ _ _ _ cert24_1879
  · exact Common74.sound _ _ _ _ cert24_1880
  · exact Common74.sound _ _ _ _ cert24_1881
  · exact Common74.sound _ _ _ _ cert24_1882
  · exact Common74.sound _ _ _ _ cert24_1883
  · exact Common74.sound _ _ _ _ cert24_1884
  · exact Common74.sound _ _ _ _ cert24_1885
  · exact Common74.sound _ _ _ _ cert24_1886
  · exact Common74.sound _ _ _ _ cert24_1887
  · exact Common74.sound _ _ _ _ cert24_1888
  · exact Common74.sound _ _ _ _ cert24_1889
  · exact Common74.sound _ _ _ _ cert24_1890
  · exact Common74.sound _ _ _ _ cert24_1891
  · exact Common74.sound _ _ _ _ cert24_1892
  · exact Common74.sound _ _ _ _ cert24_1893
  · exact Common74.sound _ _ _ _ cert24_1894
  · exact Common74.sound _ _ _ _ cert24_1895
  · exact Common74.sound _ _ _ _ cert24_1896
  · exact Common74.sound _ _ _ _ cert24_1897
end Phase75
#print axioms Phase75.done24_082
