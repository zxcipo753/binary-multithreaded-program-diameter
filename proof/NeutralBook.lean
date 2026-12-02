import GateNeutral0
import GateNeutral1
import GateNeutral2

namespace MalkisEdgeLedger
open MalkisBook MalkisStatic
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000
noncomputable def neutralBook (x : Nat) : EdgeFact := (if x < 3673862089 then findNeutral0 x else (if x < 5067000630 then findNeutral1 x else findNeutral2 x))
end MalkisEdgeLedger
