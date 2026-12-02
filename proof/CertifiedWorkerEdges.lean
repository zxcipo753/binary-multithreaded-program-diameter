import CheckedClosure
import CheckedReferences
namespace MalkisInclusion

/-- Every one of the 960 checks is valid for every assignment of the
controller-rule bits, when interpreted in the supplied reachability diagram. -/
theorem certifiedWorkerEdges (p : Nat → Bool) (m j s : Nat)
    (hm : m<4) (hj : j<15) (hs : s<16) :
    let u := m+(j-7)
    let d := m+(7-j)
    eval p (anchor u d s)=true →
      eval p (anchor (u+1-s%2) (d+s%2) (s^^^1))=true :=
  workerClosure (MalkisRefs.canonicalModel p) m j s hm hj hs

#print axioms certifiedWorkerEdges
end MalkisInclusion
