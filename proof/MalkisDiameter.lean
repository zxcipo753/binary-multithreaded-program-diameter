import OrdinaryBookProof
import FoldedBookProof
import AllSeedRows
import RepairsBookProof

/-! The four finite premises are theorems about the concrete certificate.
No program, size, reachability, or enumeration hypothesis remains. -/
theorem MalkisDiameter.exact_diameter : ∀ n : Nat, 5≤n →
    IsGreatest (OMA.S_oeis_a290642.AttainableLengths n) (3*n) :=
  MalkisPoolBound.registered MalkisEdgeLedger.all_ordinary MalkisEdgeLedger.all_workers
    MalkisSeedBank.all_seeds MalkisRepairCases.all_repairs

#print axioms MalkisDiameter.exact_diameter
