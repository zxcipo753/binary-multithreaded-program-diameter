import PositiveGrid
import PoolIndex

namespace MalkisPool
open MalkisLanes MalkisData MalkisPackets MalkisPositiveGrid

def programAt (j : Nat) := unpack programs 36 j

def contains (m : Nat) : Bool :=
  let i := MalkisPoolIndex.candidate m
  decide (i < nPrograms) && programAt i==m

def listed (m : Nat) := ∃ j < nPrograms, programAt j=m
theorem found {m} (ok : contains m=true) : listed m := by
  simp only [contains,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨_,ok⟩

def checkTerms : Nat → Nat → Nat → Bool
  | 0,r,p => if r=1 then contains p else true
  | k+1,r,p => if r < 2 then (if r=1 then contains p else true) else
    let c := unpack nodes 36 (r-2)
    checkTerms k ((c >>> 6) &&& 16383) p &&
      checkTerms k ((c >>> 20) &&& 16383) (p ||| 2^(c &&& 63))

theorem check_terms_sound {k r p} (ok : checkTerms k r p=true) :
    ∀ q∈terms (family k r), listed (p ||| q) := by
  induction k generalizing r p with
  | zero =>
    by_cases a : r=1
    · simpa [checkTerms,family,terms,a] using found (by simpa [checkTerms,a] using ok : contains p=true)
    · simp [family,a,terms]
  | succ k ih =>
    by_cases low : r < 2
    · by_cases one : r=1
      · simpa [family,terms,low,one] using found (by simpa [checkTerms,low,one] using ok : contains p=true)
      · simp [family,terms,low,one]
    · simp only [checkTerms,if_neg low,Bool.and_eq_true] at ok
      simp only [family,if_neg low,terms,List.mem_append,List.mem_map]
      intro q mem
      rcases mem with h|⟨a,h,rfl⟩
      · exact ih ok.1 q h
      · simpa only [Nat.or_assoc,Nat.or_comm,Nat.or_left_comm] using ih ok.2 a h

theorem root_covered {r} (ok : checkTerms 36 r 0=true) (p : Nat)
    (hit : satisfies p (family 36 r)=true) :
    ∃ j < nPrograms, Below (programAt j) p ∧ satisfies (programAt j) (family 36 r)=true := by
  obtain ⟨q,hq,sub⟩ := (exactTerms ..).mp hit
  have h := check_terms_sound ok q hq
  rw [Nat.zero_or] at h
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j,hj,e ▸ sub,(exactTerms ..).mpr ⟨q,hq,e ▸ fun _ b => b⟩⟩

#print axioms root_covered
end MalkisPool
