import CertifiedPositiveGrid

/-! Each compiled gate is a function of the rule columns, together with a
kernel proof of agreement with the original 36-level decision diagram. -/
namespace MalkisCircuit
open MalkisData MalkisPackets MalkisPositiveEval

structure Gate (r : Nat) where
  value : (Nat → Nat) → Nat
  correct : ∀ v, value v=run v r

def zero : Gate 0 := ⟨fun _ => 0,fun _ => rfl⟩
def unit : Gate 1 := ⟨fun _ => pool,fun _ => rfl⟩
def description (i k a b : Nat) :=
  decide (i<nNodes ∧ bit (node (i+2))=k ∧ low (node (i+2))=a ∧ high (node (i+2))=b)

theorem expand (i : Nat) (hi : i<nNodes) (v : Nat → Nat) :
    run v (i+2) = run v (low (node (i+2))) |||
      (v (bit (node (i+2))) &&& run v (high (node (i+2)))) := by
  have g := of_decide_eq_true (gatesValid i hi)
  change bit (node (i+2)) < 36 ∧ low (node (i+2)) < i+2 ∧ high (node (i+2)) < i+2 ∧
    bit (node (i+2)) < level (low (node (i+2))) ∧ bit (node (i+2)) < level (high (node (i+2))) at g
  obtain ⟨_,la,lb,oa,ob⟩ := g
  have shorten (r : Nat) (hr : r < i+2) (pos : 0<level r) : atFuel v 35 r=run v r :=
    (correct gatesValid v (Nat.le_refl nNodes) r (by omega) 35 (by omega)).symm.trans
      (table_eq_run gatesValid v (by omega))
  change atFuel v 36 (i+2) = _
  rw [atFuel,if_neg (show ¬ i+2 < 2 by omega)]
  change atFuel v 35 (low (node (i+2))) ||| (v (bit (node (i+2))) &&& atFuel v 35 (high (node (i+2)))) = _
  rw [shorten _ la (by omega),shorten _ lb (by omega)]

def join (i k a b : Nat) (proof : description i k a b=true) (l : Gate a) (h : Gate b) : Gate (i+2) where
  value v := l.value v ||| (v k &&& h.value v)
  correct v := by
    obtain ⟨lim,hk,ha,hb⟩ := of_decide_eq_true proof
    rw [expand i lim,hk,ha,hb,l.correct,h.correct]

#print axioms join
end MalkisCircuit
