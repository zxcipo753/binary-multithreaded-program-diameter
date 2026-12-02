import EdgeBook
import CompiledGates7

namespace MalkisEdgeLedger
open MalkisBook MalkisStatic
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

noncomputable def e5067000630 : EdgeFact :=
  checked none g8358 g8490 (by decide)
noncomputable def e5081549992 : EdgeFact :=
  checked none g8382 g8500 (by decide)
noncomputable def e5099130653 : EdgeFact :=
  checked none g8411 g8517 (by decide)
noncomputable def e5113680015 : EdgeFact :=
  checked none g8435 g8527 (by decide)
noncomputable def e5130654357 : EdgeFact :=
  checked none g8463 g8541 (by decide)
noncomputable def e5155509403 : EdgeFact :=
  checked none g8504 g8555 (by decide)
noncomputable def e5171877130 : EdgeFact :=
  checked none g8531 g8558 (by decide)
noncomputable def e5182182777 : EdgeFact :=
  checked none g8548 g8561 (by decide)
noncomputable def e5199787821 : EdgeFact :=
  checked none g8577 g9237 (by decide)
noncomputable def e5250104713 : EdgeFact :=
  checked none g8660 g9281 (by decide)
noncomputable def e5293147886 : EdgeFact :=
  checked none g8731 g9346 (by decide)
noncomputable def e5339828307 : EdgeFact :=
  checked none g8808 g9411 (by decide)
noncomputable def e5391358688 : EdgeFact :=
  checked none g8893 g9484 (by decide)
noncomputable def e5443495388 : EdgeFact :=
  checked none g8979 g9560 (by decide)
noncomputable def e5499269373 : EdgeFact :=
  checked none g9071 g9637 (by decide)
noncomputable def e5552011948 : EdgeFact :=
  checked none g9158 g9704 (by decide)
noncomputable def e5592628365 : EdgeFact :=
  checked none g9225 g9717 (by decide)
noncomputable def e5610815345 : EdgeFact :=
  checked none g9255 g9737 (by decide)
noncomputable def e5650220234 : EdgeFact :=
  checked none g9320 g9774 (by decide)
noncomputable def e5689625197 : EdgeFact :=
  checked none g9385 g9813 (by decide)
noncomputable def e5729030123 : EdgeFact :=
  checked none g9450 g9851 (by decide)
noncomputable def e5773891143 : EdgeFact :=
  checked none g9524 g9895 (by decide)
noncomputable def e5823602308 : EdgeFact :=
  checked none g9606 g9952 (by decide)
noncomputable def e5866644741 : EdgeFact :=
  checked none g9677 g9997 (by decide)
noncomputable def e5896955326 : EdgeFact :=
  checked none g9727 g10002 (by decide)
noncomputable def e5911504799 : EdgeFact :=
  checked none g9751 g10015 (by decide)
noncomputable def e5936966275 : EdgeFact :=
  checked none g9793 g10035 (by decide)
noncomputable def e5957577828 : EdgeFact :=
  checked none g9827 g10048 (by decide)
noncomputable def e5983645512 : EdgeFact :=
  checked none g9870 g10068 (by decide)
noncomputable def e6016988210 : EdgeFact :=
  checked none g9925 g10102 (by decide)
noncomputable def e6047905595 : EdgeFact :=
  checked none g9976 g10123 (by decide)
noncomputable def e6077609972 : EdgeFact :=
  checked none g10025 g10128 (by decide)
noncomputable def e6097615021 : EdgeFact :=
  checked none g10058 g10133 (by decide)
noncomputable def e6110345759 : EdgeFact :=
  checked none g10079 g10143 (by decide)
noncomputable def e6130350808 : EdgeFact :=
  checked none g10112 g10148 (by decide)
noncomputable def findNeutral2 (x : Nat) : EdgeFact := (if x < 5610815345 then (if x < 5199787821 then (if x < 5130654357 then (if x < 5099130653 then (if x < 5081549992 then e5067000630 else e5081549992) else (if x < 5113680015 then e5099130653 else e5113680015)) else (if x < 5171877130 then (if x < 5155509403 then e5130654357 else e5155509403) else (if x < 5182182777 then e5171877130 else e5182182777))) else (if x < 5391358688 then (if x < 5293147886 then (if x < 5250104713 then e5199787821 else e5250104713) else (if x < 5339828307 then e5293147886 else e5339828307)) else (if x < 5499269373 then (if x < 5443495388 then e5391358688 else e5443495388) else (if x < 5552011948 then e5499269373 else (if x < 5592628365 then e5552011948 else e5592628365))))) else (if x < 5936966275 then (if x < 5773891143 then (if x < 5689625197 then (if x < 5650220234 then e5610815345 else e5650220234) else (if x < 5729030123 then e5689625197 else e5729030123)) else (if x < 5866644741 then (if x < 5823602308 then e5773891143 else e5823602308) else (if x < 5896955326 then e5866644741 else (if x < 5911504799 then e5896955326 else e5911504799)))) else (if x < 6047905595 then (if x < 5983645512 then (if x < 5957577828 then e5936966275 else e5957577828) else (if x < 6016988210 then e5983645512 else e6016988210)) else (if x < 6097615021 then (if x < 6077609972 then e6047905595 else e6077609972) else (if x < 6110345759 then e6097615021 else (if x < 6130350808 then e6110345759 else e6130350808))))))
end MalkisEdgeLedger
