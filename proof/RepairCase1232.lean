import RepairRead

namespace MalkisRepairCase1232
open MalkisRepairRead MalkisTrace
set_option maxRecDepth 90000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 20000
private abbrev e := (st 1,st 2)
private abbrev f := (st 3,st 2)
private abbrev Row (m : Nat) := ∀ (h : Fin 8) (v : Bool) (l : I → Bool),
  Includes e f (by decide) (by decide) (m+h.val) m v l ∧ Includes e f (by decide) (by decide) m (m+h.val) v l
private theorem r0 : Row 0 := by decide
private theorem r1 : Row 1 := by decide
private theorem r2 : Row 2 := by decide
private theorem r3 : Row 3 := by decide
theorem proved : ForPair e f := certify (by decide) (by decide) (by
  intro m
  fin_cases m
  · exact r0
  · exact r1
  · exact r2
  · exact r3)
end MalkisRepairCase1232
