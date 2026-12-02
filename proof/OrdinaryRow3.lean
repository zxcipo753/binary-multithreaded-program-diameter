import CompleteBook

namespace MalkisEdgeLedger
open MalkisBook
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
private theorem hit0 : OrdinaryTest completeBook 3 0 := by decide
private theorem hit1 : OrdinaryTest completeBook 3 1 := by decide
private theorem hit2 : OrdinaryTest completeBook 3 2 := by decide
private theorem hit3 : OrdinaryTest completeBook 3 3 := by decide
private theorem hit4 : OrdinaryTest completeBook 3 4 := by decide
private theorem hit5 : OrdinaryTest completeBook 3 5 := by decide
private theorem hit6 : OrdinaryTest completeBook 3 6 := by decide
private theorem hit7 : OrdinaryTest completeBook 3 7 := by decide
private theorem hit8 : OrdinaryTest completeBook 3 8 := by decide
private theorem hit9 : OrdinaryTest completeBook 3 9 := by decide
theorem ordinaryRow3 (d : Nat) (hd : d≤9) : OrdinaryTest completeBook 3 d := by
  interval_cases d
  · exact hit0
  · exact hit1
  · exact hit2
  · exact hit3
  · exact hit4
  · exact hit5
  · exact hit6
  · exact hit7
  · exact hit8
  · exact hit9
end MalkisEdgeLedger
