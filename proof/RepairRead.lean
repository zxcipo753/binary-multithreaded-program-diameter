import RepairPackets
import StaticReader

namespace MalkisRepairRead
open MalkisRepairPackets MalkisStatic MalkisTrace MalkisFlux
open MalkisData MalkisPoolBound MalkisReplace
def st (i : Nat) : State := (i.testBit 0,i.testBit 1)
noncomputable def left (u d : Nat) (v : Bool) (l : I → Bool) (e f : Edge) :=
  (Source read agrees u d v l e f).bits
noncomputable def right (u d : Nat) (v : Bool) (l : I → Bool) (e f : Edge) (he : e.1≠e.2) (hf : f.1≠f.2) :=
  (conclusionP read agrees u d v l e f he hf).bits

abbrev ForPair (e f : Edge) := ∀ (m : Fin 4) (h : Fin 8) (v : Bool) (l : I → Bool),
   ∀ j<nPrograms, obligation MalkisPositiveGrid.positive (baseProgram j) (m.val+h.val) m.val v l e f ∧
    obligation MalkisPositiveGrid.positive (baseProgram j) m.val (m.val+h.val) v l e f

abbrev Includes (e f : Edge) (he : e.1≠e.2) (hf : f.1≠f.2) (u d : Nat) (v : Bool) (l : I → Bool) :=
    left u d v l e f &&& right u d v l e f he hf = left u d v l e f

theorem certify {e f : Edge} (he : e.1≠e.2) (hf : f.1≠f.2)
    (h : ∀ (m : Fin 4) (a : Fin 8) (v : Bool) (l : I → Bool),
      Includes e f he hf (m.val+a.val) m.val v l ∧ Includes e f he hf m.val (m.val+a.val) v l) : ForPair e f := by
  intro m a v l j hj
  exact ⟨from_inclusion read agrees _ _ _ _ _ _ he hf (h m a v l).1 j hj,
    from_inclusion read agrees _ _ _ _ _ _ he hf (h m a v l).2 j hj⟩

end MalkisRepairRead
