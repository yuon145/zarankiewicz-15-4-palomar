module
public import CommonNeighbors
@[expose] public section

namespace Exterior48
open Phase72 Review73
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

noncomputable def word48_0636 : List Nat := [3, 12, 48, 21, 26, 38, 69, 74, 146, 161, 168, 193, 208, 108]
noncomputable def tree48_0636 : Cert := .node [(12281,.node []),(4078,.node [(14069,.node []),(14073,.node []),(15605,.node [])]),(4089,.node [(14286,.node [])]),(4090,.node [(14069,.node []),(15605,.node [])]),(6126,.node [(11769,.node []),(12021,.node []),(12025,.node []),(12249,.node []),(12273,.node []),(16057,.node []),(16113,.node [])]),(10233,.node []),(11230,.node [(14201,.node []),(14313,.node []),(16057,.node [])]),(11257,.node [(14286,.node [])]),(11260,.node [(14195,.node [])]),(11769,.node [(14190,.node []),(14286,.node [])]),(11997,.node []),(11998,.node []),(12021,.node []),(12025,.node []),(12028,.node []),(12139,.node []),(12142,.node []),(12147,.node []),(12153,.node []),(12154,.node []),(12217,.node [(14046,.node []),(14286,.node [])]),(12238,.node []),(12249,.node []),(12250,.node []),(12265,.node []),(12268,.node []),(12273,.node []),(12280,.node []),(14045,.node [(16186,.node [])]),(14046,.node []),(14069,.node [(16186,.node [])]),(14073,.node [(16186,.node [])]),(14076,.node [(16186,.node [])]),(14187,.node []),(14190,.node [(16057,.node [])]),(14195,.node []),(14201,.node []),(14202,.node [(15605,.node []),(16057,.node [])]),(14286,.node [(16057,.node [])]),(14313,.node []),(14316,.node []),(15605,.node [(16186,.node [])]),(15987,.node []),(16057,.node []),(16113,.node []),(16186,.node []),(16242,.node [])]
theorem cert48_0636 : Common74.tested7 word48_0636 [13750, 15950, 8085, 7021, 12003, 6619, 1855, 8447] 66 tree48_0636 = true := by decide +kernel

noncomputable def word48_0637 : List Nat := [3, 12, 48, 21, 26, 38, 69, 74, 146, 161, 168, 196, 208, 105]
noncomputable def tree48_0637 : Cert := .node [(12270,.node []),(12281,.node []),(12282,.node []),(14318,.node []),(16117,.node []),(16243,.node []),(16299,.node []),(16302,.node []),(16358,.node []),(4078,.node [(14069,.node []),(14073,.node [])]),(4089,.node [(13806,.node []),(14062,.node []),(14286,.node []),(14310,.node []),(16030,.node []),(16270,.node [])]),(4090,.node [(14069,.node []),(16029,.node [])]),(6126,.node [(11769,.node []),(12021,.node []),(12025,.node []),(12249,.node []),(12273,.node []),(15219,.node []),(16057,.node []),(16113,.node []),(16241,.node [])]),(7925,.node [(10222,.node []),(10234,.node []),(14202,.node []),(14314,.node []),(16186,.node [])]),(8051,.node [(13294,.node []),(14076,.node []),(14316,.node []),(16060,.node [])]),(8107,.node [(14076,.node [])]),(8110,.node [(12249,.node []),(14073,.node [])]),(8166,.node [(10233,.node []),(14073,.node []),(14201,.node [])]),(10222,.node []),(10233,.node [(15790,.node [])]),(10234,.node [(15759,.node [])]),(11230,.node [(14201,.node []),(14251,.node []),(14313,.node []),(15845,.node []),(16057,.node []),(16185,.node []),(16297,.node [])]),(11246,.node [(16053,.node []),(16057,.node [])]),(11257,.node [(14286,.node []),(15790,.node []),(16030,.node []),(16046,.node []),(16058,.node []),(16060,.node []),(16270,.node []),(16294,.node [])]),(11258,.node [(16029,.node []),(16053,.node []),(16057,.node []),(16060,.node [])]),(11260,.node [(14195,.node [(15759,.node [])]),(15731,.node [(16057,.node [])]),(15759,.node []),(15787,.node []),(16039,.node []),(16043,.node []),(16051,.node []),(16057,.node []),(16058,.node []),(16179,.node []),(16267,.node []),(16291,.node [])]),(11758,.node [(14201,.node []),(16029,.node []),(16185,.node [])]),(11769,.node [(14190,.node []),(14254,.node []),(14286,.node []),(15278,.node []),(16030,.node []),(16174,.node []),(16270,.node [])]),(11770,.node [(16029,.node [])]),(11997,.node [(15790,.node [])]),(11998,.node []),(12014,.node []),(12021,.node [(15278,.node [])]),(12025,.node [(15278,.node [])]),(12026,.node []),(12028,.node [(15275,.node []),(15759,.node [])]),(12139,.node []),(12142,.node []),(12147,.node []),(12153,.node [(13806,.node []),(15783,.node []),(15790,.node [])]),(12154,.node []),(12203,.node []),(12206,.node [(15093,.node [])]),(12211,.node []),(12217,.node [(13806,.node []),(15334,.node []),(15719,.node [])]),(12218,.node [(15093,.node [])]),(12238,.node []),(12249,.node [(13294,.node []),(13806,.node []),(15278,.node []),(15790,.node [])]),(12250,.node []),(12262,.node []),(12265,.node []),(12266,.node []),(12268,.node []),(12273,.node [(15278,.node [])]),(12274,.node []),(12280,.node [(15759,.node [])]),(13294,.node [(16057,.node []),(16179,.node []),(16241,.node [])]),(13806,.node [(16057,.node []),(16185,.node []),(16241,.node [])]),(14045,.node [(15219,.node []),(15731,.node [])]),(14046,.node [(15275,.node []),(15787,.node [])]),(14062,.node []),(14069,.node []),(14073,.node [(15278,.node []),(15790,.node [])]),(14074,.node [(15759,.node [])]),(14076,.node [(15219,.node []),(15275,.node []),(15731,.node []),(15787,.node [])]),(14187,.node []),(14190,.node []),(14195,.node [(15278,.node []),(15759,.node [])]),(14201,.node [(15334,.node []),(15783,.node []),(15790,.node []),(15846,.node [])]),(14202,.node [(15093,.node []),(15605,.node []),(15759,.node []),(15845,.node [])]),(14251,.node []),(14254,.node [(15219,.node [])]),(14286,.node []),(14310,.node []),(14313,.node []),(14314,.node []),(14316,.node [(15219,.node []),(15731,.node [])]),(15093,.node [(16186,.node []),(16298,.node [])]),(15219,.node [(16029,.node []),(16060,.node [])]),(15275,.node [(16116,.node [])]),(15278,.node [(16113,.node [])]),(15334,.node [(16057,.node [])]),(15605,.node [(16171,.node []),(16179,.node []),(16185,.node []),(16186,.node [])]),(15719,.node [(16057,.node [])]),(15731,.node [(16029,.node []),(16053,.node []),(16057,.node []),(16060,.node [])]),(15759,.node []),(15783,.node []),(15787,.node [(15989,.node [])]),(15790,.node []),(15845,.node []),(15846,.node []),(15959,.node []),(15975,.node []),(15987,.node []),(15989,.node []),(16015,.node []),(16023,.node []),(16029,.node []),(16030,.node []),(16039,.node []),(16043,.node []),(16046,.node []),(16051,.node []),(16053,.node []),(16057,.node []),(16058,.node []),(16060,.node []),(16085,.node []),(16086,.node []),(16101,.node []),(16102,.node []),(16113,.node []),(16114,.node []),(16116,.node []),(16171,.node []),(16174,.node []),(16179,.node []),(16185,.node []),(16186,.node []),(16211,.node []),(16227,.node []),(16230,.node []),(16241,.node []),(16242,.node []),(16267,.node []),(16270,.node []),(16291,.node []),(16294,.node []),(16297,.node []),(16298,.node []),(16300,.node []),(16326,.node []),(16353,.node []),(16354,.node []),(16356,.node [])]
theorem cert48_0637 : Common74.tested7 word48_0637 [7606, 15950, 14229, 7021, 12003, 6619, 1855, 8447] 66 tree48_0637 = true := by decide +kernel

noncomputable def word48_0638 : List Nat := [3, 12, 48, 21, 26, 38, 69, 74, 146, 161, 168, 196, 224, 89]
noncomputable def tree48_0638 : Cert := .node [(4078,.node []),(4089,.node [(14310,.node [])]),(4090,.node []),(6126,.node [(15737,.node [])]),(6137,.node [(12262,.node [])]),(6138,.node []),(7673,.node []),(8121,.node []),(11260,.node [(14195,.node [])]),(12028,.node [(14195,.node []),(14251,.node []),(15275,.node []),(16185,.node [])]),(12147,.node [(13308,.node []),(14076,.node []),(14316,.node []),(14844,.node []),(15278,.node []),(15292,.node []),(15612,.node []),(15852,.node []),(16060,.node []),(16300,.node [])]),(12153,.node [(14310,.node []),(15262,.node []),(16060,.node [])]),(12203,.node [(14076,.node []),(14844,.node [])]),(12206,.node [(15737,.node [])]),(12218,.node [(15821,.node [])]),(12262,.node [(14201,.node []),(14313,.node []),(14328,.node []),(15737,.node []),(16185,.node [])]),(12265,.node [(14310,.node []),(14322,.node []),(15262,.node [])]),(12268,.node [(14195,.node []),(14322,.node [])]),(12274,.node [(14313,.node []),(14316,.node []),(15821,.node [])]),(12280,.node [(14310,.node [])]),(13308,.node []),(14076,.node [(15275,.node [])]),(14195,.node [(14844,.node []),(15262,.node []),(15278,.node []),(15292,.node []),(15612,.node []),(15821,.node []),(15852,.node [])]),(14201,.node [(15262,.node []),(15852,.node [])]),(14251,.node [(14844,.node [])]),(14254,.node [(15737,.node [])]),(14266,.node []),(14310,.node [(15737,.node [])]),(14313,.node [(15262,.node [])]),(14316,.node [(15737,.node [])]),(14322,.node []),(14328,.node []),(14844,.node []),(15262,.node [(15737,.node []),(15849,.node [])]),(15275,.node []),(15278,.node []),(15290,.node [(15821,.node [])]),(15292,.node []),(15612,.node []),(15737,.node []),(15821,.node []),(15845,.node []),(15849,.node []),(15852,.node []),(15864,.node []),(16060,.node []),(16185,.node []),(16297,.node []),(16300,.node []),(16312,.node [])]
theorem cert48_0638 : Common74.tested7 word48_0638 [7606, 15950, 14229, 7021, 7907, 10715, 1855, 8447] 66 tree48_0638 = true := by decide +kernel

noncomputable def word48_0639 : List Nat := [3, 12, 48, 21, 26, 38, 69, 74, 146, 161, 168, 200, 208, 101]
noncomputable def tree48_0639 : Cert := .node [(4078,.node []),(6126,.node []),(8043,.node []),(10234,.node []),(12026,.node []),(12154,.node []),(12203,.node []),(12206,.node []),(12262,.node []),(12266,.node []),(14074,.node []),(14202,.node []),(14251,.node []),(14254,.node []),(14310,.node []),(14314,.node []),(15994,.node []),(16043,.node []),(16106,.node []),(16171,.node []),(16203,.node []),(16234,.node [])]
theorem cert48_0639 : Common74.tested7 word48_0639 [7606, 15950, 8085, 13165, 12003, 6619, 1855, 8447] 66 tree48_0639 = true := by decide +kernel

noncomputable def word48_0640 : List Nat := [3, 12, 48, 21, 26, 38, 69, 74, 146, 164, 193, 200, 224, 57]
noncomputable def tree48_0640 : Cert := .node [(10233,.node []),(10234,.node [(15309,.node [])]),(12028,.node [(14251,.node []),(14259,.node [])]),(12153,.node []),(13305,.node [(15852,.node [])]),(13306,.node [(15852,.node [])]),(13817,.node []),(13818,.node [(15309,.node []),(15337,.node [])]),(13820,.node [(14251,.node []),(15337,.node [])]),(14251,.node [(15612,.node []),(15740,.node []),(15852,.node [])]),(14259,.node [(15309,.node []),(15612,.node []),(15740,.node []),(15852,.node [])]),(14265,.node [(15852,.node [])]),(14266,.node [(15309,.node []),(15852,.node [])]),(15097,.node []),(15100,.node []),(15225,.node [(15852,.node [])]),(15309,.node []),(15337,.node [(15740,.node [])]),(15612,.node []),(15737,.node []),(15740,.node []),(15852,.node []),(16060,.node []),(16185,.node [])]
theorem cert48_0640 : Common74.tested7 word48_0640 [7094, 15950, 15765, 5997, 7907, 3547, 9023, 8447] 66 tree48_0640 = true := by decide +kernel

noncomputable def word48_0641 : List Nat := [3, 12, 48, 21, 26, 38, 69, 74, 161, 168, 194, 196, 208, 57]
noncomputable def tree48_0641 : Cert := .node [(4092,.node []),(6126,.node [(11257,.node []),(15289,.node []),(15345,.node []),(16185,.node [])]),(7157,.node [(10234,.node []),(14202,.node []),(14314,.node []),(16186,.node [])]),(10233,.node []),(10234,.node []),(11257,.node []),(11258,.node []),(11772,.node [(14251,.node []),(15275,.node []),(15283,.node [])]),(12028,.node [(14187,.node []),(14195,.node []),(15219,.node [])]),(12154,.node []),(12217,.node []),(12280,.node []),(13305,.node []),(13306,.node []),(14187,.node []),(14195,.node []),(14201,.node []),(14202,.node []),(14251,.node []),(14313,.node []),(14314,.node []),(15219,.node []),(15275,.node []),(15283,.node []),(15289,.node []),(15290,.node []),(15345,.node []),(15346,.node []),(16171,.node []),(16179,.node []),(16185,.node []),(16186,.node []),(16242,.node []),(16297,.node [])]
theorem cert48_0641 : Common74.tested7 word48_0641 [7862, 15182, 14229, 7533, 4067, 7387, 9023, 8447] 66 tree48_0641 = true := by decide +kernel

noncomputable def word48_0642 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 133, 152, 162, 200]
noncomputable def tree48_0642 : Cert := .node [(8184,.node []),(14254,.node []),(14266,.node []),(14328,.node []),(15275,.node []),(16217,.node []),(16248,.node []),(16360,.node [])]
theorem cert48_0642 : Common74.tested7 word48_0642 [15030, 12110, 15253, 5613, 14179, 11483, 7231, 1023] 65 tree48_0642 = true := by decide +kernel

noncomputable def word48_0643 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 134, 137, 152, 224]
noncomputable def tree48_0643 : Cert := .node [(8184,.node []),(11770,.node []),(12014,.node []),(12026,.node []),(14251,.node []),(14265,.node []),(14328,.node []),(15612,.node []),(15804,.node []),(15846,.node []),(15860,.node []),(15864,.node []),(16120,.node [])]
theorem cert48_0643 : Common74.tested7 word48_0643 [14006, 15182, 15253, 9709, 12131, 7387, 7231, 1023] 65 tree48_0643 = true := by decide +kernel

noncomputable def word48_0644 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 134, 137, 168, 208]
noncomputable def tree48_0644 : Cert := .node [(11770,.node []),(12014,.node []),(12026,.node []),(12206,.node [(15993,.node [(7638,.node []),(14834,.node [])])]),(12217,.node []),(12218,.node []),(12280,.node []),(14265,.node []),(14328,.node []),(14842,.node []),(15091,.node []),(15098,.node []),(15582,.node []),(15605,.node []),(15612,.node []),(15774,.node []),(15801,.node []),(15804,.node []),(15830,.node [(15993,.node [(4014,.node []),(11179,.node []),(13227,.node [])])]),(15834,.node []),(15860,.node []),(15864,.node []),(15993,.node []),(16057,.node []),(16090,.node []),(16113,.node []),(16120,.node [])]
theorem cert48_0644 : Common74.tested7 word48_0644 [14006, 15182, 15253, 9709, 8035, 11483, 7231, 1023] 65 tree48_0644 = true := by decide +kernel

noncomputable def word48_0645 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 134, 152, 161, 200]
noncomputable def tree48_0645 : Cert := .node [(7918,.node []),(8110,.node []),(8184,.node []),(12203,.node []),(13818,.node []),(14062,.node []),(14074,.node []),(15598,.node []),(15790,.node []),(15846,.node []),(15850,.node []),(16106,.node [])]
theorem cert48_0645 : Common74.tested7 word48_0645 [11958, 15182, 15253, 5613, 14179, 11483, 7231, 1023] 65 tree48_0645 = true := by decide +kernel

noncomputable def word48_0646 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 137, 146, 164, 200]
noncomputable def tree48_0646 : Cert := .node [(7674,.node []),(7930,.node []),(8107,.node []),(8122,.node []),(8184,.node []),(15787,.node [])]
theorem cert48_0646 : Common74.tested7 word48_0646 [15030, 14158, 12181, 6637, 14179, 11483, 7231, 1023] 65 tree48_0646 = true := by decide +kernel

noncomputable def word48_0647 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 137, 146, 168, 196]
noncomputable def tree48_0647 : Cert := .node [(7674,.node [(16101,.node [])]),(7911,.node [(12280,.node [(15161,.node [])]),(15864,.node [])]),(7918,.node []),(7930,.node []),(12203,.node []),(12206,.node []),(12218,.node []),(12280,.node []),(14842,.node []),(15289,.node []),(15352,.node []),(15787,.node []),(15790,.node []),(15802,.node []),(15864,.node []),(16101,.node []),(16108,.node []),(16120,.node [])]
theorem cert48_0647 : Common74.tested7 word48_0647 [15030, 14158, 8085, 10733, 14179, 11483, 7231, 1023] 65 tree48_0647 = true := by decide +kernel

noncomputable def word48_0648 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 137, 148, 162, 200]
noncomputable def tree48_0648 : Cert := .node [(7923,.node []),(8115,.node []),(8121,.node []),(8184,.node []),(14842,.node []),(15091,.node []),(15098,.node []),(15275,.node []),(15283,.node []),(15289,.node []),(15290,.node []),(15352,.node []),(15795,.node []),(15801,.node []),(15864,.node []),(15965,.node []),(15993,.node []),(16051,.node []),(16057,.node []),(16113,.node []),(16120,.node [])]
theorem cert48_0648 : Common74.tested7 word48_0648 [15030, 12110, 14229, 6637, 14179, 11483, 7231, 1023] 65 tree48_0648 = true := by decide +kernel

noncomputable def word48_0649 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 137, 148, 168, 194]
noncomputable def tree48_0649 : Cert := .node [(16115,.node [(11900,.node []),(12092,.node []),(12148,.node []),(12152,.node [])]),(7923,.node []),(12007,.node []),(12019,.node [(15996,.node [])]),(12211,.node [(15996,.node [(13690,.node []),(13798,.node []),(13802,.node [])])]),(12217,.node [(14062,.node [(15732,.node [])])]),(12280,.node [(14055,.node []),(15987,.node []),(15989,.node [])]),(13818,.node [(15965,.node [(3815,.node []),(12198,.node [])]),(15989,.node []),(15993,.node [(12198,.node [])]),(15996,.node [(3815,.node [(15243,.node [])]),(12083,.node []),(12195,.node []),(15243,.node [])]),(16101,.node [])]),(14055,.node [(15864,.node [])]),(14062,.node [(15801,.node [(12148,.node [])])]),(14067,.node []),(14074,.node []),(14842,.node []),(15091,.node []),(15098,.node []),(15275,.node []),(15283,.node []),(15289,.node []),(15290,.node []),(15352,.node []),(15603,.node []),(15605,.node []),(15612,.node []),(15795,.node []),(15801,.node []),(15804,.node []),(15827,.node [(15996,.node [(7083,.node []),(10158,.node [])])]),(15858,.node [(15965,.node [(10158,.node [])])]),(15860,.node []),(15864,.node []),(15965,.node []),(15987,.node []),(15989,.node []),(15993,.node []),(15996,.node []),(16051,.node []),(16057,.node []),(16083,.node []),(16099,.node []),(16101,.node []),(16108,.node []),(16113,.node []),(16114,.node []),(16120,.node [])]
theorem cert48_0649 : Common74.tested7 word48_0649 [15030, 8014, 14229, 10733, 14179, 11483, 7231, 1023] 65 tree48_0649 = true := by decide +kernel

noncomputable def word48_0650 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 137, 152, 162, 196]
noncomputable def tree48_0650 : Cert := .node [(16376,.node [(3815,.node [(13726,.node [])]),(5863,.node [(13726,.node []),(15119,.node [])]),(7399,.node [(13726,.node [])]),(7783,.node [(13726,.node [])]),(10983,.node [(13726,.node [])]),(11943,.node [(13726,.node [])]),(13726,.node []),(13967,.node []),(15119,.node [])]),(7911,.node [(12280,.node [(13726,.node [(15161,.node [])]),(15161,.node [])]),(14328,.node [(13726,.node [])]),(15864,.node [(13726,.node []),(14110,.node []),(14234,.node [])]),(16248,.node [(11193,.node [(13726,.node [])]),(13726,.node [])])]),(8184,.node []),(12280,.node [(15079,.node []),(16039,.node [])]),(14251,.node []),(14254,.node []),(14259,.node []),(14265,.node []),(14266,.node []),(14328,.node []),(14842,.node []),(15079,.node []),(15086,.node []),(15091,.node []),(15098,.node []),(15275,.node []),(15278,.node []),(15283,.node []),(15289,.node []),(15290,.node []),(15352,.node []),(15864,.node []),(16039,.node []),(16101,.node []),(16108,.node []),(16120,.node []),(16167,.node []),(16248,.node []),(16291,.node []),(16294,.node []),(16297,.node []),(16300,.node []),(16306,.node []),(16312,.node []),(16344,.node []),(16356,.node []),(16360,.node []),(16368,.node [])]
theorem cert48_0650 : Common74.tested7 word48_0650 [15030, 12110, 8085, 12781, 14179, 11483, 7231, 1023] 65 tree48_0650 = true := by decide +kernel

noncomputable def word48_0651 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 138, 145, 164, 200]
noncomputable def tree48_0651 : Cert := .node [(8184,.node [(12007,.node [])]),(12007,.node [(15352,.node [])]),(12014,.node [(15289,.node [(7638,.node []),(8052,.node []),(15732,.node [])])]),(12203,.node []),(12206,.node []),(14842,.node [(16101,.node [])]),(15289,.node []),(15352,.node []),(16101,.node []),(16244,.node []),(16248,.node []),(16297,.node []),(16356,.node []),(16360,.node [])]
theorem cert48_0651 : Common74.tested7 word48_0651 [14006, 15182, 12181, 6637, 14179, 11483, 7231, 1023] 65 tree48_0651 = true := by decide +kernel

noncomputable def word48_0652 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 138, 145, 168, 196]
noncomputable def tree48_0652 : Cert := .node [(8184,.node [(12007,.node [(14750,.node [])])]),(12007,.node []),(12203,.node []),(12206,.node []),(12218,.node []),(14265,.node []),(14328,.node []),(15289,.node []),(16101,.node []),(16297,.node []),(16300,.node []),(16312,.node []),(16356,.node []),(16368,.node [])]
theorem cert48_0652 : Common74.tested7 word48_0652 [14006, 15182, 8085, 10733, 14179, 11483, 7231, 1023] 65 tree48_0652 = true := by decide +kernel

noncomputable def word48_0653 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 138, 148, 161, 200]
noncomputable def tree48_0653 : Cert := .node [(16103,.node [(8184,.node []),(4025,.node []),(4088,.node []),(6136,.node []),(6650,.node []),(7160,.node []),(7672,.node []),(7928,.node []),(8056,.node [(11193,.node [])]),(8120,.node []),(8152,.node []),(8168,.node []),(8176,.node []),(11193,.node [(15736,.node [])]),(11256,.node []),(14840,.node []),(15736,.node [])]),(7911,.node [(8184,.node [(12117,.node [])]),(14842,.node [(12061,.node []),(12089,.node []),(12117,.node []),(13948,.node [])])]),(8107,.node []),(8121,.node [(12007,.node []),(12014,.node []),(14062,.node []),(15846,.node [(13948,.node [])]),(16102,.node [])]),(8184,.node [(12007,.node []),(14055,.node []),(15079,.node []),(15591,.node []),(15975,.node []),(16039,.node []),(16071,.node []),(16099,.node []),(16101,.node []),(16102,.node [])]),(12007,.node []),(12014,.node []),(12203,.node []),(12206,.node []),(14055,.node []),(14062,.node []),(14842,.node [(15989,.node []),(16101,.node [])]),(15079,.node []),(15091,.node []),(15098,.node []),(15591,.node []),(15787,.node []),(15846,.node [(15993,.node [])]),(15850,.node [(15989,.node [])]),(15975,.node []),(15979,.node []),(15989,.node []),(15993,.node []),(16039,.node []),(16043,.node []),(16071,.node []),(16099,.node []),(16101,.node []),(16102,.node []),(16106,.node [])]
theorem cert48_0653 : Common74.tested7 word48_0653 [11958, 15182, 14229, 6637, 14179, 11483, 7231, 1023] 65 tree48_0653 = true := by decide +kernel

noncomputable def word48_0654 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 104, 138, 148, 168, 193]
noncomputable def tree48_0654 : Cert := .node [(8121,.node [(12007,.node [])]),(8184,.node [(12007,.node [])]),(12007,.node []),(12203,.node []),(12206,.node [(16113,.node [])]),(12217,.node []),(15091,.node []),(15801,.node []),(16057,.node []),(16101,.node []),(16113,.node [])]
theorem cert48_0654 : Common74.tested7 word48_0654 [7862, 15182, 14229, 10733, 14179, 11483, 7231, 1023] 65 tree48_0654 = true := by decide +kernel

noncomputable def word48_0655 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 133, 152, 162, 200, 224]
noncomputable def tree48_0655 : Cert := .node [(11770,.node []),(14842,.node []),(15290,.node []),(15738,.node []),(15850,.node [])]
theorem cert48_0655 : Common74.tested7 word48_0655 [15542, 14158, 15765, 11245, 15203, 5851, 3647, 511] 65 tree48_0655 = true := by decide +kernel

noncomputable def word48_0656 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 133, 152, 162, 200, 232]
noncomputable def tree48_0656 : Cert := .node [(11258,.node []),(11770,.node []),(12243,.node []),(12262,.node []),(12274,.node []),(12280,.node []),(14842,.node []),(15100,.node []),(15262,.node []),(15278,.node []),(15290,.node []),(15292,.node []),(15348,.node []),(15352,.node []),(15738,.node []),(15787,.node []),(15850,.node []),(16217,.node []),(16248,.node []),(16360,.node [])]
theorem cert48_0656 : Common74.tested7 word48_0656 [15542, 14158, 15765, 3053, 15203, 5851, 3647, 511] 66 tree48_0656 = true := by decide +kernel

noncomputable def word48_0657 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 133, 152, 200, 224, 170]
noncomputable def tree48_0657 : Cert := .node [(13818,.node []),(14055,.node []),(14067,.node []),(14259,.node []),(14265,.node []),(14842,.node []),(15093,.node []),(15100,.node []),(15262,.node []),(15275,.node []),(15278,.node []),(15283,.node []),(15289,.node []),(15290,.node []),(15292,.node []),(15738,.node []),(15787,.node []),(15850,.node []),(15993,.node []),(16179,.node []),(16185,.node []),(16291,.node []),(16297,.node [])]
theorem cert48_0657 : Common74.tested7 word48_0657 [15542, 8014, 15765, 5101, 15203, 3803, 9791, 511] 66 tree48_0657 = true := by decide +kernel

noncomputable def word48_0658 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 133, 162, 168, 200, 208]
noncomputable def tree48_0658 : Cert := .node [(8184,.node []),(12243,.node []),(15275,.node []),(16267,.node [])]
theorem cert48_0658 : Common74.tested7 word48_0658 [15542, 15182, 15765, 10221, 8035, 13019, 3647, 511] 65 tree48_0658 = true := by decide +kernel

noncomputable def word48_0659 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 133, 162, 168, 200, 216]
noncomputable def tree48_0659 : Cert := .node [(8184,.node []),(10234,.node []),(11258,.node []),(12243,.node [(14254,.node [])]),(12250,.node []),(12280,.node []),(14254,.node []),(15275,.node []),(16217,.node []),(16248,.node []),(16267,.node []),(16360,.node [])]
theorem cert48_0659 : Common74.tested7 word48_0659 [15542, 15182, 15765, 2029, 8035, 13019, 3647, 511] 66 tree48_0659 = true := by decide +kernel

noncomputable def word48_0660 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 133, 168, 200, 208, 170]
noncomputable def tree48_0660 : Cert := .node [(8107,.node []),(12217,.node []),(12280,.node []),(14265,.node []),(14291,.node [(15278,.node [])]),(15275,.node []),(15278,.node []),(16185,.node []),(16267,.node []),(16297,.node [])]
theorem cert48_0660 : Common74.tested7 word48_0660 [15542, 8014, 15765, 5101, 12131, 6875, 9791, 511] 66 tree48_0660 = true := by decide +kernel

noncomputable def word48_0661 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 134, 137, 152, 200, 224]
noncomputable def tree48_0661 : Cert := .node [(10234,.node []),(12028,.node []),(12220,.node []),(12262,.node []),(12276,.node []),(12280,.node []),(13306,.node []),(14069,.node []),(14076,.node []),(15275,.node []),(15338,.node [])]
theorem cert48_0661 : Common74.tested7 word48_0661 [15030, 15694, 15765, 9197, 14179, 7899, 3647, 511] 65 tree48_0661 = true := by decide +kernel

noncomputable def word48_0662 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 134, 137, 152, 224, 232]
noncomputable def tree48_0662 : Cert := .node [(6138,.node []),(7932,.node []),(8124,.node []),(8166,.node []),(8180,.node []),(8184,.node []),(10234,.node [(14069,.node [])]),(12028,.node [(15275,.node [])]),(12220,.node []),(12262,.node [(15289,.node []),(16120,.node [])]),(12276,.node [(14074,.node []),(15275,.node [])]),(12280,.node [(14069,.node [])]),(13306,.node []),(14046,.node []),(14062,.node []),(14069,.node []),(14074,.node []),(14076,.node []),(14842,.node []),(15275,.node []),(15289,.node []),(15338,.node []),(15352,.node []),(16120,.node [])]
theorem cert48_0662 : Common74.tested7 word48_0662 [15030, 15694, 15765, 5101, 14179, 3803, 3647, 511] 66 tree48_0662 = true := by decide +kernel

noncomputable def word48_0663 : List Nat := [3, 12, 48, 21, 26, 38, 69, 82, 97, 134, 137, 168, 200, 208]
noncomputable def tree48_0663 : Cert := .node [(7925,.node [(10234,.node []),(11770,.node [(15243,.node [])]),(12250,.node [(14763,.node [])])]),(7932,.node []),(10234,.node []),(11770,.node []),(11998,.node []),(12021,.node []),(12028,.node []),(12190,.node []),(12217,.node []),(12220,.node []),(12246,.node [(15993,.node [(6062,.node []),(14763,.node [])])]),(12250,.node []),(12276,.node []),(12280,.node []),(14254,.node []),(15993,.node [])]
theorem cert48_0663 : Common74.tested7 word48_0663 [15030, 15694, 15765, 9197, 8035, 14043, 3647, 511] 65 tree48_0663 = true := by decide +kernel

noncomputable def part48_039 : List (List Nat) := [word48_0636,word48_0637,word48_0638,word48_0639,word48_0640,word48_0641,word48_0642,word48_0643,word48_0644,word48_0645,word48_0646,word48_0647,word48_0648,word48_0649,word48_0650,word48_0651,word48_0652,word48_0653,word48_0654,word48_0655,word48_0656,word48_0657,word48_0658,word48_0659,word48_0660,word48_0661,word48_0662,word48_0663]
theorem done48_039 (U : List Nat) (h : U ∈ part48_039) : fastFinish U = false := by
  simp only [part48_039,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Common74.sound _ _ _ _ cert48_0636
  · exact Common74.sound _ _ _ _ cert48_0637
  · exact Common74.sound _ _ _ _ cert48_0638
  · exact Common74.sound _ _ _ _ cert48_0639
  · exact Common74.sound _ _ _ _ cert48_0640
  · exact Common74.sound _ _ _ _ cert48_0641
  · exact Common74.sound _ _ _ _ cert48_0642
  · exact Common74.sound _ _ _ _ cert48_0643
  · exact Common74.sound _ _ _ _ cert48_0644
  · exact Common74.sound _ _ _ _ cert48_0645
  · exact Common74.sound _ _ _ _ cert48_0646
  · exact Common74.sound _ _ _ _ cert48_0647
  · exact Common74.sound _ _ _ _ cert48_0648
  · exact Common74.sound _ _ _ _ cert48_0649
  · exact Common74.sound _ _ _ _ cert48_0650
  · exact Common74.sound _ _ _ _ cert48_0651
  · exact Common74.sound _ _ _ _ cert48_0652
  · exact Common74.sound _ _ _ _ cert48_0653
  · exact Common74.sound _ _ _ _ cert48_0654
  · exact Common74.sound _ _ _ _ cert48_0655
  · exact Common74.sound _ _ _ _ cert48_0656
  · exact Common74.sound _ _ _ _ cert48_0657
  · exact Common74.sound _ _ _ _ cert48_0658
  · exact Common74.sound _ _ _ _ cert48_0659
  · exact Common74.sound _ _ _ _ cert48_0660
  · exact Common74.sound _ _ _ _ cert48_0661
  · exact Common74.sound _ _ _ _ cert48_0662
  · exact Common74.sound _ _ _ _ cert48_0663
end Exterior48
#print axioms Exterior48.done48_039
