import FlatPoolData
import PoolReduction

namespace MalkisFlatMeaning
open MalkisPool MalkisPackets MalkisLanes MalkisPositiveGrid

def chunk (x : Nat) (a : Array Nat) (j : Nat) :=
  MalkisFlat.read x 1152 j == a[j]?.getD 0

theorem fromChunk {x a i} (ok : chunk x a (i/32)=true) :
    MalkisFlat.read x 36 i=unpack a 36 i := by
  have word : a[i/32]?.getD 0 = MalkisFlat.read x 1152 (i/32) := (beq_iff_eq.mp ok).symm
  unfold unpack
  rw [word]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [MalkisFlat.read,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases low : b<36
  · have inner : 36*(i%32)+b<1152 := by omega
    have pos : b+36*i = (36*(i%32)+b)+1152*(i/32) := by omega
    simp [low,inner,pos]
  · simp [low]

set_option exponentiation.threshold 2000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem nodeChunks : MalkisRefs.Segment (chunk MalkisFlat.nodes MalkisData.nodes) 0 318 :=
  MalkisRefs.interval _ _ (by decide)
private theorem programChunks : MalkisRefs.Segment (chunk MalkisFlat.programs MalkisData.programs) 0 475 :=
  MalkisRefs.interval _ _ (by decide)

theorem listed_of_mem {m} (h : MalkisFlat.mem m=true) : listed m := by
  obtain ⟨bound,value⟩ := Bool.and_eq_true_iff.mp h
  let j := MalkisFlat.candidate m
  have small : j<15200 := of_decide_eq_true bound
  refine ⟨j,small,?_⟩
  change unpack MalkisData.programs 36 j=m
  rw [← fromChunk (programChunks (j/32) (by omega) (by omega))]
  exact beq_iff_eq.mp value

theorem term_sound {k r p} (ok : MalkisFlat.test k r p=true) :
    ∀ q∈terms (family k r), listed (p ||| q) := by
  induction k generalizing r p with
  | zero =>
    by_cases a : r=1
    · simpa [family,terms,a] using listed_of_mem (by simpa [MalkisFlat.test,a] using ok : MalkisFlat.mem p=true)
    · simp [family,a,terms]
  | succ k ih =>
    by_cases low : r<2
    · by_cases one : r=1
      · simpa [family,terms,low,one] using listed_of_mem (by simpa [MalkisFlat.test,low,one] using ok : MalkisFlat.mem p=true)
      · simp [family,terms,low,one]
    · simp only [MalkisFlat.test,if_neg low,Bool.and_eq_true,decide_eq_true_eq] at ok
      have bound := ok.1
      rw [fromChunk (nodeChunks ((r-2)/32) (by omega) (by omega))] at ok
      simp only [family,if_neg low,terms,List.mem_append,List.mem_map]
      intro q mem
      rcases mem with h|⟨a,h,rfl⟩
      · exact ih ok.2.1 q h
      · simpa only [Nat.or_assoc,Nat.or_comm,Nat.or_left_comm] using ih ok.2.2 a h

#print axioms term_sound
end MalkisFlatMeaning
