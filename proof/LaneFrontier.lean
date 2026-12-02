import RootIdentities
import CertifiedPool
import DistanceFrontier

namespace MalkisLaneFrontier
open MalkisTrace MalkisMachine MalkisMeaning MalkisAnchor MalkisFinite MalkisCounters
open MalkisLift MalkisFrontier MalkisRootIdentities MalkisPoolReduction MalkisPositiveGrid
open MalkisData
def Frontier (P : MalkisTrace.Program) (u d : Nat) (s : Config) :=
  (0 < u → 0 < d → ¬ MalkisPositiveGrid.positive P (u-1,d-1) s false) ∧
  (0 < u → s.1=true → ¬ MalkisPositiveGrid.positive P (u-1,d) (false,s.2) false) ∧
  (0 < d → s.1=false → ¬ MalkisPositiveGrid.positive P (u,d-1) (true,s.2) false)

abbrev LaneSeeds := ∀ j<nPrograms, ∀ u d s v, fold 5 u d=(u,d) →
  (v=true → u+d=0 ∧ s.1=false) → Frontier (MalkisMasks.rules (atMask j)) u d s →
  MalkisPositiveGrid.positive (MalkisMasks.rules (atMask j)) (u,d) s v →
  ShortAt (MalkisMasks.rules (atMask j)) s u d v

theorem witness {P} (seeds : LaneSeeds) (u d : Nat) (hu : u≤9) (hd : d≤9) (s : Config) (v : Bool)
    (ok : MalkisPositiveGrid.positive P (u,d) s v) : ShortAt P s u d v := by
  generalize total : u+d=k
  induction k using Nat.strong_induction_on generalizing u d s v with
  | h k ih =>
    by_cases folded : fold 5 u d=(u,d)
    · have build (b : Bool) (needed : b=true → u+d=0 ∧ s.1=false) (has : MalkisPositiveGrid.positive P (u,d) s b) :
          ShortAt P s u d b := by
        by_cases basis : Frontier P u d s
        · obtain ⟨j,hj,sub,hit⟩ := pick MalkisRootCover.covered hu hd has
          have keep : Frontier (MalkisMasks.rules (atMask j)) u d s := by
            rcases basis with ⟨pair,up,down⟩
            exact ⟨fun x y h => pair x y (monotone _ _ _ _ _ sub h),
              fun x y h => up x y (monotone _ _ _ _ _ sub h),
              fun x y h => down x y (monotone _ _ _ _ _ sub h)⟩
          exact MalkisMonotone.cost sub (seeds j hj u d s b folded needed keep hit)
        · unfold Frontier at basis
          simp only [not_and_or,Classical.not_imp,not_not] at basis
          rcases basis with ⟨hu,hd,small⟩|⟨hu,shared,small⟩|⟨hd,shared,small⟩
          · have old := unmarked (ih _ (by omega) (u-1) (d-1) (by omega) (by omega) s false small rfl)
            have next := balanced old
            apply restoreMark _ (fun _ => .inl (by omega))
            convert next using 1 <;> omega
          · have old := unmarked (ih _ (by omega) (u-1) d (by omega) hd (false,s.2) false small rfl)
            have e : (true,s.2)=s := Prod.ext shared.symm rfl
            have next := lastUp old
            rw [e,Nat.sub_add_cancel hu] at next
            exact restoreMark next (fun _ => .inl (by omega))
          · have old := unmarked (ih _ (by omega) u (d-1) hu (by omega) (true,s.2) false small rfl)
            have e : (false,s.2)=s := Prod.ext shared.symm rfl
            have next := lastDown old
            rw [e,Nat.sub_add_cancel hd] at next
            exact restoreMark next (fun _ => .inl (by omega))
      by_cases free : 0 < u+d ∨ s.1=true
      · have h0 := build false (by simp) ((markPositive P u d s v hu hd free).mp ok)
        exact restoreMark (unmarked h0) (fun _ => free)
      · exact build v (fun _ => ⟨by omega, Bool.eq_false_iff.mpr (fun h => free (.inr h))⟩) ok
    · have lt := limits_fall folded
      have nonzero : 0<u+d := by omega
      have canon := (foldPositive P u d s false hu hd).mp
        ((markPositive P u d s v hu hd (.inl nonzero)).mp ok)
      obtain ⟨smallU,smallD⟩ := MalkisAnchor.fold_bound u d
      have old := unmarked (ih _ (total ▸ lt) (fold 5 u d).1 (fold 5 u d).2 smallU smallD s false canon rfl)
      exact restoreMark (from_finite old) (fun _ => .inl nonzero)

#print axioms witness
end MalkisLaneFrontier
