import LaneFrontier
import CertifiedPositiveGrid

/-! A finite program-level interface for the registered diameter bound.
Each hypothesis is indexed only by the 15,200 listed programs, or by a
bitwise implication on those programs. -/
namespace MalkisPoolBound
open MalkisTrace MalkisMeaning MalkisFinite MalkisAnchor MalkisCounters MalkisGrid
open MalkisReplace MalkisLanes MalkisPool MalkisPoolReduction MalkisPositiveGrid
open MalkisData MalkisPackets MalkisLaneImp MalkisPositiveEval

abbrev F := MalkisPositiveGrid.positive

theorem transfer {P} {u d u' d' : Nat} {s t : Config} {v v' : Bool} (hu : u≤9) (hd : d≤9)
    (bits : implication (cellRoot u d s v) (cellRoot u' d' t v') none)
    (h : F P (u,d) s v) : F P (u',d') t v' :=
  extend_flags (MalkisRootCover.covered u d s v hu hd)
    (fun j hj i => MalkisPlanes.column i j hj) bits (by simp) h

def EdgeBits (u d : Nat) (s : Config) (v : Bool) (a b : Nat) (t : Config) (w : Bool) :=
  implication (cellRoot u d s v) (cellRoot a b t w) none

structure Ordinary : Prop where
  core : CoreBits
  up : ∀ u<9, ∀ d≤9, ∀ l v, EdgeBits u d (false,l) v (u+1) d (true,l) true
  down : ∀ u≤9, ∀ d<9, ∀ l v, EdgeBits u d (true,l) v u (d+1) (false,l) true
  forget : ∀ u≤9, ∀ d≤9, ∀ s, EdgeBits u d s true u d s false

def FoldedEdges (u d : Nat) := ∀ l,
  EdgeBits (fold 5 u d).1 (fold 5 u d).2 (false,l) false (fold 5 (u+1) d).1
    (fold 5 (u+1) d).2 (true,l) false ∧
  EdgeBits (fold 5 u d).1 (fold 5 u d).2 (true,l) false (fold 5 u (d+1)).1
    (fold 5 u (d+1)).2 (false,l) false

theorem forward (ordinary : Ordinary) (P) : Forward P initial (fun u d => F P (u,d)) := by
  constructor
  · have e : root 0 0 (stateIndex (false,initial)) 0=1 := by decide
    change satisfies _ (family 36 (root 0 0 (stateIndex (false,initial)) 0))=true
    rw [e]; rfl
  · intro u hu d hd s t v edge h
    exact controllerClosure ordinary.core P u d hu hd edge h
  · intro u hu d hd l v h
    exact transfer (by omega) hd (ordinary.up u hu d hd l v) h
  · intro u hu d hd l v h
    exact transfer hu (by omega) (ordinary.down u hu d hd l v) h
  · intro u hu d hd s h
    exact transfer hu hd (ordinary.forget u hu d hd s) h

theorem folded (u d : Nat) (test : FoldedEdges u d) (P) :
    folded_step (fun a b => F P (a,b)) u d := by
  obtain ⟨a,b⟩ := fold_bound u d
  intro l
  exact ⟨transfer a b (test l).1,transfer a b (test l).2⟩

abbrev Repairs := ∀ m≤3, ∀ h≤7, ∀ j<nPrograms, ∀ v l e f,
  e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 →
  obligation F (MalkisMasks.rules (atMask j)) (m+h) m v l e f ∧
    obligation F (MalkisMasks.rules (atMask j)) m (m+h) v l e f

theorem registered (ordinary : Ordinary)
    (workers : ∀ m≤3, ∀ h≤7, FoldedEdges (m+h) m ∧ FoldedEdges m (m+h))
    (seeds : MalkisLaneFrontier.LaneSeeds) (repairs : Repairs) :
    ∀ n : Nat, 5≤n → IsGreatest (OMA.S_oeis_a290642.AttainableLengths n) (3*n) := by
  apply MalkisRegistered.registered_of_finite (F:=F)
  · refine ⟨forward ordinary,?_,?_⟩
    · intro P u hu d hd s v yes
      exact MalkisLaneFrontier.witness seeds u d hu hd s v yes
    · intro P m hm h hh
      exact ⟨folded _ _ (workers m hm h hh).1 P,folded _ _ (workers m hm h hh).2 P⟩
  · intro m hm h hh P v l e f he hf initial middle
    exact ⟨replacement (fun j hj => (repairs m hm h hh j hj v l e f he hf initial middle).1),
      replacement (fun j hj => (repairs m hm h hh j hj v l e f he hf initial middle).2)⟩

#print axioms registered
end MalkisPoolBound
