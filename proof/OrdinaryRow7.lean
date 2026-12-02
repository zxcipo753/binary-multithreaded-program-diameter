import CompleteBook

namespace MalkisEdgeLedger
open MalkisBook
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
private theorem hit0 : OrdinaryTest completeBook 7 0 := by decide
private theorem hit1 : OrdinaryTest completeBook 7 1 := by decide
private theorem hit2 : OrdinaryTest completeBook 7 2 := by decide
private theorem hit3 : OrdinaryTest completeBook 7 3 := by decide
private theorem hit4 : OrdinaryTest completeBook 7 4 := by decide
private theorem hit5 : OrdinaryTest completeBook 7 5 := by decide
private theorem hit6 : OrdinaryTest completeBook 7 6 := by decide
private theorem hit7 : OrdinaryTest completeBook 7 7 := by decide
private theorem hit8 : OrdinaryTest completeBook 7 8 := by decide
private theorem hit9 : OrdinaryTest completeBook 7 9 := by decide
theorem ordinaryRow7 (d : Nat) (hd : d≤9) : OrdinaryTest completeBook 7 d := by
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
