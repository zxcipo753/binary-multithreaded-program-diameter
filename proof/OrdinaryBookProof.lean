import OrdinaryRow0
import OrdinaryRow1
import OrdinaryRow2
import OrdinaryRow3
import OrdinaryRow4
import OrdinaryRow5
import OrdinaryRow6
import OrdinaryRow7
import OrdinaryRow8
import OrdinaryRow9

namespace MalkisEdgeLedger
open MalkisBook MalkisPoolBound
theorem all_ordinary : Ordinary := ordinary completeBook (by
  intro u hu d hd
  interval_cases u
  · exact ordinaryRow0 d hd
  · exact ordinaryRow1 d hd
  · exact ordinaryRow2 d hd
  · exact ordinaryRow3 d hd
  · exact ordinaryRow4 d hd
  · exact ordinaryRow5 d hd
  · exact ordinaryRow6 d hd
  · exact ordinaryRow7 d hd
  · exact ordinaryRow8 d hd
  · exact ordinaryRow9 d hd)
#print axioms all_ordinary
end MalkisEdgeLedger
