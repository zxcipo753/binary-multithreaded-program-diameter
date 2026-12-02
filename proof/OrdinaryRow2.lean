import CompleteBook

namespace MalkisEdgeLedger
open MalkisBook
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
private theorem hit0 : OrdinaryTest completeBook 2 0 := by decide
private theorem hit1 : OrdinaryTest completeBook 2 1 := by decide
private theorem hit2 : OrdinaryTest completeBook 2 2 := by decide
private theorem hit3 : OrdinaryTest completeBook 2 3 := by decide
private theorem hit4 : OrdinaryTest completeBook 2 4 := by decide
private theorem hit5 : OrdinaryTest completeBook 2 5 := by decide
private theorem hit6 : OrdinaryTest completeBook 2 6 := by decide
private theorem hit7 : OrdinaryTest completeBook 2 7 := by decide
private theorem hit8 : OrdinaryTest completeBook 2 8 := by decide
private theorem hit9 : OrdinaryTest completeBook 2 9 := by decide
theorem ordinaryRow2 (d : Nat) (hd : d≤9) : OrdinaryTest completeBook 2 d := by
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
