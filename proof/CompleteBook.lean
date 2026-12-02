import NeutralBook
import ForcedBook

namespace MalkisEdgeLedger
open MalkisBook
noncomputable def completeBook (x : Nat) : EdgeFact := if x%37=36 then neutralBook x else forcedBook x
end MalkisEdgeLedger
