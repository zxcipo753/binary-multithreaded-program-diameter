import CertifiedPlanes

/-! Replacing one controller by the two observed edges changes exactly
its twelve rule columns. Each bit still describes the indicated labelled program. -/
namespace MalkisExchangePlanes
open MalkisTrace MalkisFlux MalkisEncoding MalkisMasks MalkisReplace MalkisPoolReduction
open MalkisPackets MalkisData MalkisPool MalkisPositiveGrid

def pairBits (e f : Edge) := 2^(idx 0 e) ||| 2^(idx 0 f)
def changed (actor : I) (e f : Edge) (k : Nat) :=
  if k/12=actor.val then (if (pairBits e f).testBit (k%12) then pool else 0) else baseVal k

private theorem codes : ∀ (a : I) (g : Edge), g.1≠g.2 →
    (idx a g)/12=a.val ∧ (idx a g)%12=idx 0 g := by decide

private theorem decode : ∀ k : Fin 36, ∃ x : I × Edge, x.2.1≠x.2.2 ∧ idx x.1 x.2=k.val := by decide

theorem pair_bits {e f g : Edge} (he : e.1≠e.2) (hf : f.1≠f.2) (hg : g.1≠g.2) :
    (pairBits e f).testBit (idx 0 g)=true ↔ two e f g := by
  simp only [pairBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,two]
  exact or_congr ⟨fun k => (unique_code 0 0 e g he hg k).2.symm,fun k => k ▸ rfl⟩
    ⟨fun k => (unique_code 0 0 f g hf hg k).2.symm,fun k => k ▸ rfl⟩

theorem changed_bits {j : Nat} (hj : j<nPrograms) (a : I) {e f : Edge}
    (he : e.1≠e.2) (hf : f.1≠f.2) (k : Nat) :
    (changed a e f k).testBit j =
    (mask (Function.update (rules (atMask j)) a (two e f))).testBit k := by
  by_cases small : k<36
  · obtain ⟨⟨i,g⟩,hg,rfl⟩ := decode ⟨k,small⟩
    obtain ⟨division,rest⟩ := codes i g hg
    by_cases atActor : i=a
    · subst i
      simp only [changed,division,rest]
      apply Bool.eq_iff_iff.mpr
      rw [faithful _ a g hg,Function.update_self,← pair_bits he hf hg]
      cases h : (pairBits e f).testBit (idx 0 g) <;> simp [activeLane j hj]
    · have valNe : i.val≠a.val := fun eq => atActor (Fin.ext eq)
      rw [changed,division,if_neg valNe,MalkisPlanes.column _ j hj]
      apply Bool.eq_iff_iff.mpr
      rw [faithful _ i g hg,Function.update_of_ne atActor]
      exact ⟨fun h => ⟨hg,h⟩,And.right⟩
  · have actorSmall := a.isLt
    have ne : k/12 ≠ a.val := by omega
    have m := (encode (Function.update (rules (atMask j)) a (two e f))).isLt
    have lim : 2^36 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have left : programAt j<2^k := lt_of_lt_of_le (atMask j).isLt lim
    have right : mask (Function.update (rules (atMask j)) a (two e f))<2^k := lt_of_lt_of_le m lim
    simp only [changed,if_neg ne,MalkisPlanes.column k j hj,
      Nat.testBit_lt_two_pow left,Nat.testBit_lt_two_pow right]

theorem exchanged_lane {j : Nat} (hj : j<nPrograms) (a : I) {e f : Edge}
    (he : e.1≠e.2) (hf : f.1≠f.2) (r : Nat) :
    (tableReplacing run a.val (pairBits e f) r).testBit j =
      MalkisLanes.satisfies (mask (Function.update (rules (atMask j)) a (two e f))) (family 36 r) :=
by
  unfold tableReplacing
  change (run (changed a e f) r).testBit j = _
  exact lane (mask (Function.update (rules (atMask j)) a (two e f))) j hj
    (changed a e f) (changed_bits hj a he hf) r

#print axioms exchanged_lane
end MalkisExchangePlanes
