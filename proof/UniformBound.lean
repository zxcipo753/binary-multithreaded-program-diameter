import MalkisDiameter

/-! Adding an independent thread with one private flip raises each attainable
minimum length by one. Applied below five threads, this gives the small cases
of the uniform upper bound from the diameter theorem at five threads. -/
namespace MalkisDiameter
open OMA.S_oeis_a290642

namespace Padding

/-- The new thread has label zero; the old label `i` becomes `i.succ`. -/
private def program {n} (P : Program n) : Program (n + 1) :=
  Fin.cases (fun a b => a.1 = b.1 ∧ a.2 = false ∧ b.2 = true) P

private def extend {n} (b : Bool) (s : State n) : State (n + 1) :=
  (s.1, Fin.cases b s.2)

private def project {n} (s : State (n + 1)) : State n :=
  (s.1, fun i => s.2 i.succ)

private theorem liftStep {n} {P : Program n} {s t : State n} (h : Step P s t) (b : Bool) :
    Step (program P) (extend b s) (extend b t) := by
  obtain ⟨i, edge, fixed⟩ := h
  refine ⟨i.succ, edge, ?_⟩
  intro j
  refine Fin.cases (fun _ => rfl) (fun k hk => ?_) j
  exact fixed k (fun e => hk (congrArg Fin.succ e))

private theorem liftPath {n} {P : Program n} {s t : State n} {m : Nat}
    (path : PathLength P m s t) (b : Bool) :
    PathLength (program P) m (extend b s) (extend b t) := by
  induction m generalizing s with
  | zero => exact congrArg (extend b) path
  | succ m ih =>
    obtain ⟨u, step, tail⟩ := path
    exact ⟨extend b u, liftStep step b, ih tail⟩

private theorem flip {n} (P : Program n) (s : State n) :
    Step (program P) (extend false s) (extend true s) := by
  refine ⟨0, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro j
  exact Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl) j

private theorem projectStep {n} {P : Program n} {s t : State (n + 1)}
    (h : Step (program P) s t) :
    (project s = project t ∧ s.2 0 = false ∧ t.2 0 = true) ∨
      (Step P (project s) (project t) ∧ s.2 0 = t.2 0) := by
  obtain ⟨i, edge, fixed⟩ := h
  revert edge fixed
  refine Fin.cases ?_ (fun k => ?_) i
  · intro edge fixed
    exact .inl ⟨Prod.ext edge.1 (funext fun j => fixed j.succ j.succ_ne_zero), edge.2⟩
  · intro edge fixed
    refine .inr ⟨⟨k, edge, fun j h => fixed j.succ (fun e => h (Fin.succ_inj.mp e))⟩, ?_⟩
    exact fixed 0 k.succ_ne_zero.symm

/-- Erasing the new thread's step subtracts the change in its private bit. -/
private theorem erase {n} {P : Program n} {s t : State (n + 1)} {m : Nat}
    (path : PathLength (program P) m s t) :
    ∃ j, PathLength P j (project s) (project t) ∧
      j + (t.2 0).toNat = (s.2 0).toNat + m := by
  induction m generalizing s with
  | zero =>
    change s = t at path
    subst t
    exact ⟨0, rfl, by omega⟩
  | succ m ih =>
    obtain ⟨u, step, tail⟩ := path
    obtain ⟨j, projected, cost⟩ := ih tail
    rcases projectStep step with ⟨same, off, on⟩ | ⟨move, same⟩
    · refine ⟨j, same ▸ projected, ?_⟩
      simp [off, on] at cost ⊢
      omega
    · exact ⟨j + 1, ⟨_, move, projected⟩, by rw [same]; omega⟩

/-- A reachable pair at distance `k` gives a pair at distance `k + 1` with
one additional thread, even for directed, heterogeneous program rules. -/
theorem attainable_succ {n k : Nat} (hk : k ∈ AttainableLengths n) :
    k + 1 ∈ AttainableLengths (n + 1) := by
  obtain ⟨P, s, t, least⟩ := hk
  refine ⟨program P, extend false s, extend true t, ⟨?_, ?_⟩⟩
  · exact ⟨extend true s, flip P s, liftPath least.1 true⟩
  · intro m hm
    obtain ⟨j, projected, cost⟩ := erase hm
    have lower : k ≤ j := least.2 projected
    change j + 1 = 0 + m at cost
    omega

end Padding

/-- For any thread count, all finite distances are bounded by
`max (3*n) (n+10)`. For three and four threads this gives 13 and 14. -/
theorem uniform_upper_bound {n k : Nat} (hk : k ∈ AttainableLengths n) :
    k ≤ max (3 * n) (n + 10) := by
  by_cases five : 5 ≤ n
  · exact ((exact_diameter n five).2 hk).trans (le_max_left _ _)
  have padded (r : Nat) : k + r ∈ AttainableLengths (n + r) := by
    induction r with
    | zero => simpa using hk
    | succ r ih => exact Padding.attainable_succ ih
  have atFive : k + (5 - n) ∈ AttainableLengths 5 := by
    simpa only [show n + (5 - n) = 5 by omega] using padded (5 - n)
  have upper := (exact_diameter 5 (by decide)).2 atFive
  omega

#print axioms Padding.attainable_succ
#print axioms uniform_upper_bound
end MalkisDiameter
