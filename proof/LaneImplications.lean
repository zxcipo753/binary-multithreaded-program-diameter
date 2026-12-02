import PositiveGrid
import PoolReduction

/-! A bitwise implication on minimal programs gives a universal implication
even when the conclusion may use an additional permitted controller edge. -/
namespace MalkisLaneImp
open MalkisPackets MalkisData MalkisLanes MalkisPositiveGrid MalkisPool MalkisPoolReduction
open MalkisEncoding MalkisGrid MalkisTrace MalkisFlux MalkisAnchor

def forceMask (m : Nat) : Option Nat → Nat
  | none => m
  | some k => m ||| 2^k

def forcePlanes (k : Option Nat) (i : Nat) := if k=some i then pool else baseVal i

theorem forced_bits {j : Nat} (hi : j<nPrograms)
    (columns : ∀ i, (baseVal i).testBit j=(programAt j).testBit i) (k : Option Nat) (i : Nat) :
    (forcePlanes k i).testBit j=(forceMask (programAt j) k).testBit i := by
  cases k with
  | none => simpa [forcePlanes,forceMask] using columns i
  | some k =>
    by_cases e : k=i
    · subst k; simp [forcePlanes,forceMask,activeLane j hi]
    · simp [forcePlanes,forceMask,e,columns i]

theorem extend_flags {before after : Nat} {k : Option Nat} {p : Nat}
    (covered : ∀ q∈terms (family 36 before), listed q)
    (columns : ∀ j<nPrograms, ∀ i, (baseVal i).testBit j=(programAt j).testBit i)
    (bitwise : run baseVal before &&& run (forcePlanes k) after = run baseVal before)
    (allowed : ∀ i, k=some i → p.testBit i=true)
    (src : satisfies p (family 36 before)=true) : satisfies p (family 36 after)=true := by
  obtain ⟨q,mem,sub⟩ := (exactTerms ..).mp src
  obtain ⟨j,hj,eq⟩ := covered q mem
  have base := lane (programAt j) j hj baseVal (columns j hj) before
  have hit : (run baseVal before).testBit j=true := base.trans ((exactTerms ..).mpr
    ⟨q,mem,eq ▸ fun _ => id⟩)
  have imp := congrArg (fun x : Nat => x.testBit j) bitwise
  simp only [Nat.testBit_and,hit,Bool.true_and] at imp
  have dst := lane (forceMask (programAt j) k) j hj _ (forced_bits hj (columns j hj) k) after
  obtain ⟨t,mt,below⟩ := (exactTerms ..).mp (dst.symm.trans imp)
  apply (exactTerms ..).mpr
  refine ⟨t,mt,trans below ?_⟩
  rw [eq]
  cases k with
  | none => exact sub
  | some k =>
    intro i h
    simp only [forceMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with hp|rfl
    · exact sub _ hp
    · exact allowed _ rfl

def cellRoot (u d : Nat) (s : Config) (v : Bool) := root u d (stateIndex s) v.toNat

def permBit (i : I) (e : Edge) : Option Nat := if e.1=e.2 then none else some (idx i e)

def implication (a b : Nat) (k : Option Nat) :=
  run baseVal a &&& run (forcePlanes k) b = run baseVal a

abbrev CoreBits := ∀ u≤9, ∀ d≤9, ∀ (s : Config) (i : I) (t : State) (v : Bool),
    implication (cellRoot u d s v) (cellRoot u d (place s i t) (v || t.1)) (permBit i (entry s i,t))

theorem core (cover : CoversRoot) (columns : ∀ j<nPrograms, ∀ i, (baseVal i).testBit j=(programAt j).testBit i)
    (bits : CoreBits) (P : MalkisTrace.Program) (u d : Nat) (hu : u≤9) (hd : d≤9) {s t v}
    (edge : Core P s t) (before : positive P (u,d) s v) : positive P (u,d) t (v || t.1) := by
  obtain ⟨i,e,step⟩ := edge
  cases step with
  | inner _ _ target good =>
    apply extend_flags (cover u d s v hu hd) columns (bits u hu d hd s i target v) _ before
    intro k hk
    by_cases same : entry s i=target
    · simp [permBit,same] at hk
    · simp [permBit,same] at hk
      subst k
      exact (faithful P i (entry s i,target) same).mpr good

#print axioms core
end MalkisLaneImp
