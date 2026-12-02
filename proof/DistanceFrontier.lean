import RuleMasks

namespace MalkisFrontier
open MalkisTrace MalkisMachine MalkisMeaning MalkisAnchor MalkisFinite MalkisInterface
open MalkisMasks MalkisCounters MalkisLift MalkisGrid MalkisReplace

def ShortAt (P : MalkisTrace.Program) (s : Config) (u d : Nat) (v : Bool) :=
  boundedSupport P initial s u d v (limit u d v)

theorem unmarked {P s u d v} (p : ShortAt P s u d v) : Short P (false,initial) s u d := by
  obtain ⟨w,r,x,y,_,k⟩ := p
  exact ⟨w,r,x,y,by rwa [limit_eq] at k⟩

theorem restoreMark {P s u d v} (p : Short P (false,initial) s u d)
    (need : v=true → 0 < u+d ∨ s.1=true) : ShortAt P s u d v := by
  obtain ⟨w,r,a,b,len⟩ := p
  have trace := path_of_exec r
  rw [a,b] at trace
  exact ⟨w,r,a,b,fun h => visits trace (need h),by rwa [limit_eq]⟩

theorem lastUp {P l u d} (p : Short P (false,initial) (false,l) u d) :
    Short P (false,initial) (true,l) (u+1) d := by
  obtain ⟨w,r,a,b,len⟩ := p
  exact ⟨w++[.up],r.append (.cons (.up _) (.nil _)),by simp [ups] at a ⊢; omega,
    by simpa [downs] using b,by simp; unfold cap at *; omega⟩

theorem lastDown {P l u d} (p : Short P (false,initial) (true,l) u d) :
    Short P (false,initial) (false,l) u (d+1) := by
  obtain ⟨w,r,a,b,len⟩ := p
  exact ⟨w++[.down],r.append (.cons (.down _) (.nil _)),by simpa [ups] using a,
    by simp [downs] at b ⊢; omega,by simp; unfold cap at *; omega⟩

/-- A finite anchor needs its own tape only when neither a balanced pair
nor a final flip from a smaller feasible cell applies. -/
def Boundary (P : MalkisTrace.Program) (u d : Nat) (s : Config) :=
  (0 < u → 0 < d → ¬ table P (u-1,d-1) s false) ∧
  (0 < u → s.1=true → ¬ table P (u-1,d) (false,s.2) false) ∧
  (0 < d → s.1=false → ¬ table P (u,d-1) (true,s.2) false)

abbrev Seeds (P : MalkisTrace.Program) := ∀ u d s v, fold 5 u d=(u,d) →
  (v=true → u+d=0 ∧ s.1=false) → Boundary P u d s →
  table P (u,d) s v → ShortAt P s u d v

theorem limits_fall {u d} (diff : fold 5 u d≠(u,d)) :
    (fold 5 u d).1+(fold 5 u d).2 < u+d := by
  by_contra h
  apply diff
  apply Prod.ext <;> simp only [fold,clip] at h ⊢ <;> split_ifs at * <;> omega

theorem anchor_needed {P} (seeds : Seeds P) (u d : Nat) (s : Config) (v : Bool)
    (ok : table P (u,d) s v) : ShortAt P s u d v := by
  generalize total : u+d=k
  induction k using Nat.strong_induction_on generalizing u d s v with
  | h k ih =>
    by_cases folded : fold 5 u d=(u,d)
    · have build (b : Bool) (needed : b=true → u+d=0 ∧ s.1=false) (has : table P (u,d) s b) :
          ShortAt P s u d b := by
        by_cases basis : Boundary P u d s
        · exact seeds u d s b folded needed basis has
        · unfold Boundary at basis
          simp only [not_and_or,Classical.not_imp,not_not] at basis
          rcases basis with ⟨hu,hd,small⟩|⟨hu,shared,small⟩|⟨hd,shared,small⟩
          · have old := unmarked (ih _ (by omega) (u-1) (d-1) s false small rfl)
            have next := balanced old
            apply restoreMark _ (fun _ => .inl (by omega))
            convert next using 1 <;> omega
          · have old := unmarked (ih _ (by omega) (u-1) d (false,s.2) false small rfl)
            have e : (true,s.2)=s := Prod.ext shared.symm rfl
            have next := lastUp old
            rw [e,Nat.sub_add_cancel hu] at next
            exact restoreMark next (fun _ => .inl (by omega))
          · have old := unmarked (ih _ (by omega) u (d-1) (true,s.2) false small rfl)
            have e : (false,s.2)=s := Prod.ext shared.symm rfl
            have next := lastDown old
            rw [e,Nat.sub_add_cancel hd] at next
            exact restoreMark next (fun _ => .inl (by omega))
      by_cases free : 0 < u+d ∨ s.1=true
      · have h0 := build false (by simp) ⟨ok.1,by simp⟩
        exact restoreMark (unmarked h0) (fun _ => free)
      · exact build v (fun _ => ⟨by omega, Bool.eq_false_iff.mpr (fun h => free (.inr h))⟩) ok
    · have lt := limits_fall folded
      have canon : table P (fold 5 u d) s false := by
        refine ⟨?_,by simp⟩
        simpa only [copies,fold_fix] using ok.1
      have old := unmarked (ih ((fold 5 u d).1+(fold 5 u d).2) (total ▸ lt)
        (fold 5 u d).1 (fold 5 u d).2 s false canon rfl)
      exact restoreMark (from_finite old) (fun _ => .inl (by omega))

#print axioms anchor_needed
end MalkisFrontier
