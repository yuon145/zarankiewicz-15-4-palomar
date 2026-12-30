module
public import CommonNeighbors
@[expose] public section

namespace Phase75
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def word24_0137 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 53, 182]
def tree24_0137 : Cert := .node [(14314,.node [(16293,.node [])]),(15338,.node []),(15346,.node [(16108,.node [])]),(16108,.node []),(16230,.node []),(16293,.node [(16338,.node [])]),(16300,.node [(16338,.node [])]),(16325,.node []),(16326,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0137 : Common74.tested7 word24_0137 [10204, 7358, 2941, 14803, 3899, 1783, 15887, 4591] 66 tree24_0137 = true := by decide +kernel

def word24_0138 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 54, 149]
def tree24_0138 : Cert := .node [(16108,.node []),(16293,.node []),(16300,.node [])]
theorem cert24_0138 : Common74.tested7 word24_0138 [6108, 11454, 2941, 14803, 3899, 9975, 15887, 4591] 65 tree24_0138 = true := by decide +kernel

def word24_0139 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 54, 177]
def tree24_0139 : Cert := .node [(16230,.node []),(16293,.node [])]
theorem cert24_0139 : Common74.tested7 word24_0139 [6108, 11454, 11133, 14803, 3899, 1783, 15887, 4591] 65 tree24_0139 = true := by decide +kernel

def word24_0140 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 54, 180]
def tree24_0140 : Cert := .node [(16230,.node []),(16293,.node [])]
theorem cert24_0140 : Common74.tested7 word24_0140 [14300, 11454, 2941, 14803, 3899, 1783, 15887, 4591] 65 tree24_0140 = true := by decide +kernel

def word24_0141 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 54, 181]
def tree24_0141 : Cert := .node [(16108,.node []),(16230,.node []),(16293,.node []),(16300,.node [])]
theorem cert24_0141 : Common74.tested7 word24_0141 [6108, 11454, 2941, 14803, 3899, 1783, 15887, 4591] 66 tree24_0141 = true := by decide +kernel

def word24_0142 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 140, 161, 180, 55]
def tree24_0142 : Cert := .node [(14314,.node [(16293,.node [])]),(15338,.node []),(15346,.node []),(16230,.node []),(16293,.node [(16338,.node [])]),(16325,.node []),(16326,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0142 : Common74.tested7 word24_0142 [6108, 7358, 2941, 14803, 3899, 1783, 15887, 8687] 66 tree24_0142 = true := by decide +kernel

def word24_0143 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 46, 165, 180]
def tree24_0143 : Cert := .node [(8170,.node []),(12266,.node [(15255,.node [])]),(14842,.node []),(15098,.node [(16353,.node []),(16356,.node [])]),(15255,.node [(16360,.node [])]),(15338,.node []),(15346,.node [(16105,.node []),(16108,.node []),(16300,.node [])]),(15773,.node []),(15864,.node []),(16105,.node []),(16108,.node []),(16120,.node []),(16300,.node []),(16329,.node []),(16353,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0143 : Common74.tested7 word24_0143 [11228, 13502, 1917, 13779, 6971, 1783, 15887, 2543] 66 tree24_0143 = true := by decide +kernel

def word24_0144 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 54, 165, 172]
def tree24_0144 : Cert := .node [(15255,.node [(16120,.node [])]),(15773,.node [(16242,.node [])]),(16105,.node []),(16108,.node [(16291,.node [])]),(16120,.node [(16291,.node [])]),(16227,.node [(16300,.node [])]),(16230,.node []),(16242,.node [(16300,.node [])]),(16291,.node [(16300,.node [])]),(16300,.node [])]
theorem cert24_0144 : Common74.tested7 word24_0144 [11228, 13502, 1917, 7635, 13115, 1783, 15887, 2543] 66 tree24_0144 = true := by decide +kernel

def word24_0145 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 46, 53]
def tree24_0145 : Cert := .node [(14314,.node []),(14842,.node []),(15255,.node []),(15346,.node []),(15773,.node []),(15864,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0145 : Common74.tested7 word24_0145 [7132, 11454, 1917, 11731, 6971, 1783, 15887, 12783] 65 tree24_0145 = true := by decide +kernel

def word24_0146 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 46, 177]
def tree24_0146 : Cert := .node [(14314,.node [(15255,.node [])]),(14842,.node []),(15255,.node []),(15346,.node []),(15864,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0146 : Common74.tested7 word24_0146 [7132, 11454, 10109, 11731, 6971, 1783, 15887, 4591] 65 tree24_0146 = true := by decide +kernel

def word24_0147 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 46, 180]
def tree24_0147 : Cert := .node [(14314,.node []),(16353,.node []),(16356,.node [])]
theorem cert24_0147 : Common74.tested7 word24_0147 [15324, 11454, 1917, 11731, 6971, 1783, 15887, 4591] 65 tree24_0147 = true := by decide +kernel

def word24_0148 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 46, 181]
def tree24_0148 : Cert := .node [(14314,.node [(15255,.node [])]),(14842,.node []),(15255,.node []),(15346,.node []),(15773,.node []),(15864,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0148 : Common74.tested7 word24_0148 [7132, 11454, 1917, 11731, 6971, 1783, 15887, 4591] 66 tree24_0148 = true := by decide +kernel

def word24_0149 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 54, 141]
def tree24_0149 : Cert := .node [(15773,.node []),(16105,.node []),(16108,.node []),(16120,.node []),(16300,.node [])]
theorem cert24_0149 : Common74.tested7 word24_0149 [7132, 11454, 1917, 7635, 11067, 9975, 15887, 4591] 65 tree24_0149 = true := by decide +kernel

def word24_0150 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 54, 173]
def tree24_0150 : Cert := .node [(15255,.node []),(15773,.node []),(16105,.node []),(16108,.node [(16291,.node [])]),(16120,.node [(16291,.node [])]),(16227,.node [(16300,.node [])]),(16230,.node []),(16242,.node [(16300,.node [])]),(16291,.node []),(16300,.node [])]
theorem cert24_0150 : Common74.tested7 word24_0150 [7132, 11454, 1917, 7635, 11067, 1783, 15887, 4591] 66 tree24_0150 = true := by decide +kernel

def word24_0151 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 145, 164, 166, 61]
def tree24_0151 : Cert := .node [(12266,.node []),(14314,.node []),(15850,.node []),(16230,.node []),(16326,.node []),(16353,.node []),(16354,.node []),(16356,.node [])]
theorem cert24_0151 : Common74.tested7 word24_0151 [7132, 11454, 1917, 7635, 6971, 1783, 15887, 8687] 66 tree24_0151 = true := by decide +kernel

def word24_0152 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 161, 46, 149, 180]
def tree24_0152 : Cert := .node [(8170,.node []),(12266,.node []),(12274,.node [(16108,.node [])]),(15338,.node [(16293,.node []),(16308,.node [])]),(15581,.node []),(15860,.node []),(16108,.node []),(16293,.node []),(16300,.node []),(16308,.node []),(16325,.node []),(16353,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0152 : Common74.tested7 word24_0152 [11228, 13502, 1917, 13779, 3899, 4855, 15887, 2543] 66 tree24_0152 = true := by decide +kernel

def word24_0153 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 161, 53, 142, 180]
def tree24_0153 : Cert := .node [(8170,.node [(15581,.node [])]),(8178,.node []),(14314,.node [(15581,.node [])]),(14322,.node []),(14842,.node [(16293,.node [])]),(15098,.node [(16293,.node [])]),(15338,.node [(15581,.node []),(16293,.node []),(16308,.node [])]),(15346,.node [(16293,.node []),(16300,.node [])]),(15581,.node []),(15860,.node []),(16108,.node []),(16293,.node []),(16300,.node []),(16308,.node []),(16325,.node []),(16353,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0153 : Common74.tested7 word24_0153 [13276, 11454, 1917, 11731, 5947, 4855, 15887, 2543] 66 tree24_0153 = true := by decide +kernel

def word24_0154 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 161, 53, 150, 172]
def tree24_0154 : Cert := .node [(8170,.node []),(12274,.node [(16108,.node [])]),(15255,.node [(16360,.node [])]),(15338,.node [(16023,.node []),(16167,.node []),(16182,.node []),(16293,.node []),(16308,.node [])]),(15734,.node [(16353,.node []),(16360,.node [])]),(16023,.node [(16360,.node [])]),(16108,.node [(16227,.node []),(16242,.node []),(16291,.node []),(16306,.node [])]),(16167,.node []),(16182,.node []),(16199,.node [(16360,.node [])]),(16227,.node []),(16230,.node []),(16242,.node [(16325,.node [])]),(16263,.node [(16360,.node [])]),(16278,.node [(16353,.node []),(16360,.node [])]),(16291,.node []),(16293,.node []),(16300,.node []),(16306,.node [(16325,.node [])]),(16308,.node []),(16325,.node []),(16326,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0154 : Common74.tested7 word24_0154 [13276, 11454, 1917, 7635, 10043, 4855, 15887, 2543] 66 tree24_0154 = true := by decide +kernel

def word24_0155 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 161, 53, 156, 166]
def tree24_0155 : Cert := .node [(16362,.node []),(16370,.node []),(8170,.node []),(8178,.node []),(12266,.node []),(12274,.node [(16108,.node [])]),(14314,.node []),(14322,.node []),(14842,.node [(16293,.node [])]),(15098,.node [(16230,.node []),(16293,.node [])]),(15338,.node [(16182,.node []),(16293,.node [])]),(15346,.node [(16293,.node []),(16300,.node [])]),(15734,.node [(16353,.node []),(16360,.node [])]),(15834,.node [(16293,.node [])]),(15850,.node [(16293,.node [])]),(15858,.node [(16108,.node []),(16293,.node []),(16300,.node [])]),(16090,.node [(16293,.node [])]),(16106,.node [(16293,.node [])]),(16108,.node [(16242,.node []),(16306,.node [])]),(16114,.node [(16293,.node []),(16300,.node [])]),(16182,.node []),(16230,.node []),(16234,.node [(16325,.node [])]),(16242,.node [(16325,.node [])]),(16293,.node [(16330,.node []),(16338,.node [])]),(16298,.node [(16325,.node [])]),(16300,.node [(16338,.node [])]),(16306,.node [(16325,.node [])]),(16325,.node []),(16326,.node []),(16330,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0155 : Common74.tested7 word24_0155 [13276, 7358, 1917, 11731, 10043, 4855, 15887, 2543] 66 tree24_0155 = true := by decide +kernel

def word24_0156 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 161, 54, 141, 180]
def tree24_0156 : Cert := .node [(14751,.node []),(15581,.node []),(16108,.node []),(16230,.node []),(16278,.node []),(16293,.node []),(16300,.node []),(16308,.node [])]
theorem cert24_0156 : Common74.tested7 word24_0156 [11228, 13502, 1917, 11731, 5947, 4855, 15887, 2543] 66 tree24_0156 = true := by decide +kernel

def word24_0157 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 161, 54, 149, 172]
def tree24_0157 : Cert := .node [(15247,.node [(16242,.node [])]),(15581,.node [(16242,.node [])]),(15734,.node []),(16108,.node [(16227,.node []),(16242,.node []),(16291,.node [])]),(16167,.node []),(16182,.node []),(16199,.node []),(16227,.node []),(16230,.node []),(16242,.node []),(16263,.node []),(16291,.node []),(16293,.node []),(16300,.node []),(16308,.node [])]
theorem cert24_0157 : Common74.tested7 word24_0157 [11228, 13502, 1917, 7635, 10043, 4855, 15887, 2543] 66 tree24_0157 = true := by decide +kernel

def word24_0158 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 46, 149, 177]
def tree24_0158 : Cert := .node [(11770,.node [(16293,.node [])]),(12183,.node [(15338,.node [])]),(12274,.node []),(15338,.node [(15549,.node []),(15797,.node []),(16277,.node []),(16293,.node []),(16308,.node [])]),(15549,.node []),(15581,.node []),(15609,.node []),(15612,.node []),(15773,.node []),(15797,.node []),(15804,.node []),(15829,.node []),(15833,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(16277,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16337,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0158 : Common74.tested7 word24_0158 [4060, 13502, 9085, 13779, 3899, 4855, 15887, 2543] 66 tree24_0158 = true := by decide +kernel

def word24_0159 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 51, 141, 180]
def tree24_0159 : Cert := .node [(12266,.node []),(15338,.node [(16293,.node [])]),(16105,.node [(16230,.node [])]),(16230,.node []),(16293,.node []),(16326,.node []),(16354,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0159 : Common74.tested7 word24_0159 [10204, 13502, 2941, 11731, 5947, 4855, 15887, 2543] 66 tree24_0159 = true := by decide +kernel

def word24_0160 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 53, 141, 178]
def tree24_0160 : Cert := .node [(12026,.node [(16293,.node [])]),(12183,.node []),(12266,.node []),(15338,.node [(15581,.node []),(15773,.node []),(15797,.node []),(16277,.node []),(16293,.node []),(16308,.node [])]),(15549,.node [(16354,.node [])]),(15581,.node []),(15609,.node [(16230,.node [])]),(15612,.node []),(15767,.node []),(15773,.node []),(15797,.node []),(15804,.node []),(16089,.node [(16230,.node [])]),(16105,.node [(16230,.node []),(16278,.node []),(16308,.node [])]),(16120,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16277,.node []),(16278,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16326,.node []),(16329,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0160 : Common74.tested7 word24_0160 [10204, 7358, 9085, 11731, 5947, 4855, 15887, 2543] 66 tree24_0160 = true := by decide +kernel

def word24_0161 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 53, 142, 177]
def tree24_0161 : Cert := .node [(7674,.node [(16293,.node [])]),(8178,.node []),(13727,.node [(15338,.node [(16293,.node [])]),(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(13818,.node [(16293,.node [])]),(14322,.node []),(14842,.node [(16293,.node [])]),(15098,.node [(16293,.node [])]),(15338,.node [(15581,.node []),(15773,.node []),(15797,.node []),(16277,.node []),(16293,.node []),(16308,.node [])]),(15346,.node [(16293,.node [])]),(15549,.node []),(15581,.node []),(15609,.node []),(15612,.node []),(15773,.node []),(15797,.node []),(15804,.node []),(15829,.node []),(15833,.node []),(15857,.node []),(15860,.node []),(15864,.node []),(16277,.node []),(16293,.node []),(16308,.node []),(16325,.node []),(16337,.node []),(16353,.node []),(16356,.node []),(16368,.node [])]
theorem cert24_0161 : Common74.tested7 word24_0161 [6108, 11454, 9085, 11731, 5947, 4855, 15887, 2543] 66 tree24_0161 = true := by decide +kernel

def word24_0162 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 53, 150, 169]
def tree24_0162 : Cert := .node [(16279,.node []),(8087,.node []),(8170,.node []),(12183,.node [(16360,.node [])]),(12274,.node [(16108,.node [])]),(14231,.node [(15338,.node [])]),(15255,.node [(16360,.node [])]),(15338,.node [(15671,.node []),(15773,.node []),(15797,.node []),(16023,.node []),(16151,.node []),(16277,.node [])]),(15671,.node [(16360,.node [])]),(15703,.node []),(15731,.node [(16108,.node []),(16300,.node [])]),(15734,.node []),(15767,.node []),(15773,.node []),(15795,.node [(16108,.node [])]),(15797,.node []),(16023,.node [(16360,.node [])]),(16108,.node [(16211,.node []),(16227,.node []),(16242,.node []),(16275,.node []),(16291,.node []),(16306,.node [])]),(16151,.node [(16360,.node [])]),(16167,.node []),(16182,.node []),(16199,.node []),(16211,.node [(16300,.node [])]),(16227,.node []),(16230,.node []),(16242,.node []),(16263,.node []),(16275,.node []),(16277,.node []),(16278,.node []),(16291,.node []),(16293,.node []),(16300,.node []),(16306,.node []),(16308,.node []),(16325,.node []),(16326,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node [])]
theorem cert24_0162 : Common74.tested7 word24_0162 [6108, 11454, 9085, 7635, 10043, 4855, 15887, 2543] 66 tree24_0162 = true := by decide +kernel

def word24_0163 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 53, 153, 166]
def tree24_0163 : Cert := .node [(7674,.node []),(7930,.node []),(8170,.node []),(8178,.node []),(14842,.node []),(15098,.node []),(15338,.node [(15581,.node [])]),(15346,.node []),(15581,.node []),(15609,.node [(16230,.node [])]),(15610,.node []),(15850,.node []),(16114,.node []),(16230,.node []),(16326,.node []),(16353,.node []),(16354,.node []),(16356,.node [])]
theorem cert24_0163 : Common74.tested7 word24_0163 [10204, 7358, 4989, 11731, 10043, 4855, 15887, 2543] 66 tree24_0163 = true := by decide +kernel

def word24_0164 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 53, 156, 163]
def tree24_0164 : Cert := .node [(15866,.node [(16293,.node [])]),(16122,.node [(16293,.node [])]),(16362,.node []),(16370,.node []),(7674,.node [(16293,.node [])]),(7930,.node [(16293,.node [])]),(8170,.node [(16293,.node [])]),(8178,.node [(16293,.node [])]),(11770,.node [(16293,.node [])]),(12026,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(12266,.node []),(12274,.node []),(13818,.node [(16293,.node [])]),(14074,.node [(16293,.node [])]),(14314,.node []),(14322,.node []),(14842,.node [(16293,.node [])]),(15098,.node [(16230,.node []),(16293,.node [])]),(15338,.node []),(15346,.node []),(15609,.node [(15734,.node []),(16182,.node []),(16230,.node []),(16242,.node []),(16326,.node []),(16354,.node []),(16356,.node [])]),(15610,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15734,.node [(16120,.node []),(16353,.node []),(16360,.node [])]),(15738,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15802,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(15834,.node [(16293,.node [])]),(15850,.node [(16293,.node [])]),(15858,.node [(16293,.node [])]),(15864,.node [(16230,.node []),(16293,.node [])]),(15994,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(16058,.node [(16293,.node []),(16325,.node []),(16353,.node []),(16356,.node [])]),(16090,.node [(16293,.node [])]),(16106,.node [(16293,.node [])]),(16114,.node [(16293,.node [])]),(16120,.node [(16230,.node []),(16293,.node [])]),(16182,.node []),(16230,.node []),(16234,.node [(16325,.node [])]),(16242,.node [(16325,.node [])]),(16293,.node [(16330,.node []),(16338,.node [])]),(16298,.node [(16325,.node [])]),(16306,.node [(16325,.node [])]),(16325,.node []),(16326,.node []),(16330,.node []),(16338,.node []),(16353,.node []),(16354,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert24_0164 : Common74.tested7 word24_0164 [6108, 7358, 9085, 11731, 10043, 4855, 15887, 2543] 66 tree24_0164 = true := by decide +kernel

def word24_0165 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 54, 141, 177]
def tree24_0165 : Cert := .node [(11679,.node []),(11935,.node []),(12026,.node [(16293,.node [])]),(12175,.node []),(12183,.node []),(14751,.node [(15609,.node []),(16089,.node []),(16105,.node []),(16120,.node [])]),(15549,.node []),(15581,.node []),(15609,.node [(16230,.node [])]),(15612,.node []),(15703,.node []),(15767,.node []),(15773,.node []),(15797,.node []),(15804,.node []),(16029,.node []),(16045,.node []),(16060,.node []),(16077,.node []),(16089,.node [(16230,.node [])]),(16105,.node [(16230,.node []),(16278,.node []),(16308,.node [])]),(16108,.node []),(16120,.node [(16230,.node []),(16293,.node [])]),(16230,.node []),(16269,.node []),(16277,.node []),(16278,.node []),(16293,.node []),(16300,.node []),(16308,.node [])]
theorem cert24_0165 : Common74.tested7 word24_0165 [4060, 13502, 9085, 11731, 5947, 4855, 15887, 2543] 66 tree24_0165 = true := by decide +kernel

def word24_0166 : List Nat := [3, 5, 24, 40, 192, 73, 82, 84, 98, 138, 164, 54, 149, 169]
def tree24_0166 : Cert := .node [(8079,.node []),(12183,.node []),(15581,.node []),(15671,.node []),(15703,.node []),(15731,.node [(16108,.node []),(16300,.node [])]),(15734,.node []),(15773,.node []),(15797,.node []),(16108,.node [(16211,.node []),(16227,.node []),(16242,.node []),(16291,.node [])]),(16151,.node []),(16167,.node []),(16182,.node []),(16199,.node []),(16211,.node [(16300,.node [])]),(16227,.node []),(16230,.node []),(16242,.node []),(16263,.node []),(16277,.node []),(16291,.node []),(16293,.node []),(16300,.node []),(16308,.node [])]
theorem cert24_0166 : Common74.tested7 word24_0166 [4060, 13502, 9085, 7635, 10043, 4855, 15887, 2543] 66 tree24_0166 = true := by decide +kernel

def part24_005 : List (List Nat) := [word24_0137,word24_0138,word24_0139,word24_0140,word24_0141,word24_0142,word24_0143,word24_0144,word24_0145,word24_0146,word24_0147,word24_0148,word24_0149,word24_0150,word24_0151,word24_0152,word24_0153,word24_0154,word24_0155,word24_0156,word24_0157,word24_0158,word24_0159,word24_0160,word24_0161,word24_0162,word24_0163,word24_0164,word24_0165,word24_0166]
theorem done24_005 (U : List Nat) (h : U ∈ part24_005) : fastFinish U = false := by
  simp only [part24_005,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert24_0137
  · exact Common74.sound _ _ _ _ cert24_0138
  · exact Common74.sound _ _ _ _ cert24_0139
  · exact Common74.sound _ _ _ _ cert24_0140
  · exact Common74.sound _ _ _ _ cert24_0141
  · exact Common74.sound _ _ _ _ cert24_0142
  · exact Common74.sound _ _ _ _ cert24_0143
  · exact Common74.sound _ _ _ _ cert24_0144
  · exact Common74.sound _ _ _ _ cert24_0145
  · exact Common74.sound _ _ _ _ cert24_0146
  · exact Common74.sound _ _ _ _ cert24_0147
  · exact Common74.sound _ _ _ _ cert24_0148
  · exact Common74.sound _ _ _ _ cert24_0149
  · exact Common74.sound _ _ _ _ cert24_0150
  · exact Common74.sound _ _ _ _ cert24_0151
  · exact Common74.sound _ _ _ _ cert24_0152
  · exact Common74.sound _ _ _ _ cert24_0153
  · exact Common74.sound _ _ _ _ cert24_0154
  · exact Common74.sound _ _ _ _ cert24_0155
  · exact Common74.sound _ _ _ _ cert24_0156
  · exact Common74.sound _ _ _ _ cert24_0157
  · exact Common74.sound _ _ _ _ cert24_0158
  · exact Common74.sound _ _ _ _ cert24_0159
  · exact Common74.sound _ _ _ _ cert24_0160
  · exact Common74.sound _ _ _ _ cert24_0161
  · exact Common74.sound _ _ _ _ cert24_0162
  · exact Common74.sound _ _ _ _ cert24_0163
  · exact Common74.sound _ _ _ _ cert24_0164
  · exact Common74.sound _ _ _ _ cert24_0165
  · exact Common74.sound _ _ _ _ cert24_0166
end Phase75
#print axioms Phase75.done24_005
