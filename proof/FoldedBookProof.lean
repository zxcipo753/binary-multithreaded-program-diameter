import NeutralBook

namespace MalkisEdgeLedger
open MalkisBook MalkisPoolBound
abbrev WorkerRow (m : Nat) := ∀ h : Fin 8,
    WorkerTest neutralBook (m+h.val) m ∧ WorkerTest neutralBook m (m+h.val)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
private theorem row0 : WorkerRow 0 := by decide
private theorem row1 : WorkerRow 1 := by decide
private theorem row2 : WorkerRow 2 := by decide
private theorem row3 : WorkerRow 3 := by decide

theorem all_workers (m : Nat) (hm : m≤3) (h : Nat) (hh : h≤7) :
    FoldedEdges (m+h) m ∧ FoldedEdges m (m+h) := by
  have all : WorkerRow m := by
    interval_cases m
    · exact row0
    · exact row1
    · exact row2
    · exact row3
  exact ⟨worker (all ⟨h,by omega⟩).1,worker (all ⟨h,by omega⟩).2⟩

#print axioms all_workers
end MalkisEdgeLedger
