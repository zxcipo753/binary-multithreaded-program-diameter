import RuleMasks
import CheckPackets

/-! Positive decision diagrams describe upward-closed sets of local rules.
A successful lookup supplies a particular finite set of required edges. -/
namespace MalkisPositiveGrid
open MalkisLanes MalkisData MalkisPackets MalkisTrace MalkisEncoding MalkisGrid
open MalkisReplace MalkisMonotone

def family : Nat → Nat → Family
  | 0,i => if i=1 then .unit else .none
  | k+1,i =>
    if i < 2 then (if i=1 then .unit else .none) else
    let c := unpack nodes 36 (i-2)
    .node (c &&& 63) (family k ((c >>> 6) &&& 16383)) (family k ((c >>> 20) &&& 16383))

theorem packet_family (p : Nat → Nat) (depth i : Nat) :
    packet pool p (family depth i)=atFuel p depth i := by
  induction depth generalizing i with
  | zero => by_cases eq : i=1 <;> simp [family,packet,atFuel,eq]
  | succ n ih =>
    by_cases small : i < 2
    · by_cases eq : i=1 <;> simp [family,packet,atFuel,small,eq]
    · simp only [family,atFuel,if_neg small,packet,ih]

def positive : Answer := fun P x s v =>
  satisfies (mask P) (family 36 (root x.1 x.2 (stateIndex s) v.toNat))=true

theorem true_iff (P x s v) : positive P x s v ↔
    ∃ q ∈ terms (family 36 (root x.1 x.2 (stateIndex s) v.toNat)), Below q (mask P) := exactTerms ..

theorem trans {a b c} (h : Below a b) (g : Below b c) : Below a c := fun k bit => g _ (h _ bit)
theorem mask_extends {P Q : MalkisTrace.Program} (h : Extends P Q) : Below (mask P) (mask Q) := by
  classical
  intro k hk
  have inside : k∈active P := Finset.mem_toList.mp ((pack_spec ..).mp hk)
  obtain ⟨⟨i,e⟩,mem,rfl⟩ := Finset.mem_image.mp inside
  obtain ⟨ne,yes⟩ := (Finset.mem_filter.mp mem).2
  exact (faithful Q i e ne).mpr (h i e yes)

theorem monotone : Increasing positive := by
  intro P Q p s v sub h
  obtain ⟨q,mem,less⟩ := (true_iff ..).mp h
  exact (true_iff ..).mpr ⟨q,mem,trans less (mask_extends sub)⟩

theorem activeLane (j : Nat) (hj : j < nPrograms) : pool.testBit j=true := by
  simp [pool,Nat.testBit_two_pow_sub_one,hj]

theorem lane (p : Nat) (j : Nat) (hj : j < nPrograms) (vals : Nat → Nat)
    (bits : ∀ i, (vals i).testBit j=p.testBit i) (rootId : Nat) :
    (MalkisPackets.run vals rootId).testBit j=satisfies p (family 36 rootId) := by
  rw [MalkisPackets.run,← packet_family]
  exact packet_exact (activeLane j hj) bits _

#print axioms monotone
#print axioms lane
end MalkisPositiveGrid
