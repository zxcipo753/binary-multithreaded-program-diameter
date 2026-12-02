import DistanceFrontier
import ShortTapes

namespace MalkisPermute
open MalkisTrace MalkisAnchor MalkisMeaning MalkisFrontier MalkisMonotone

def state (π : Equiv.Perm I) (s : Config) : Config := (s.1,fun i => s.2 (π i))
def permuted (π : Equiv.Perm I) (P : Program) : Program := fun i => P (π i)
def action (π : Equiv.Perm I) : Move → Move
  | .core i e => .core (π.symm i) e
  | .up => .up
  | .down => .down

theorem put (π : Equiv.Perm I) (s : Config) (i : I) (b) :
    state π (place s i b)=place (state π s) (π.symm i) b := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j=π.symm i
  · subst j; simp [state,place]
  · have other : π j≠i := fun eq => h (by rw [← eq]; simp)
    simp [state,place,h,other]

theorem step {P s a t} (π : Equiv.Perm I) (h : Legal P s a t) :
    Legal (permuted π P) (state π s) (action π a) (state π t) := by
  cases h with
  | inner s i dest allow =>
    rw [put]
    simpa [state,permuted,action,entry] using
      Legal.inner (P:=permuted π P) (state π s) (π.symm i) dest
        (by simpa [permuted,entry,state] using allow)
  | up | down => constructor

theorem run {P s w t} (π : Equiv.Perm I) (h : Exec P s w t) :
    Exec (permuted π P) (state π s) (w.map (action π)) (state π t) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (step _ e) ih

theorem stats (π : Equiv.Perm I) (w : List Move) :
    ups (w.map (action π))=ups w ∧ downs (w.map (action π))=downs w ∧
      visited (w.map (action π))=visited w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨u,d,v⟩ := ih
    cases a <;> simp_all [ups,downs,action,visited,arrives]

theorem transfer {P Q s u d v} (π : Equiv.Perm I) (sub : Extends (permuted π P) Q)
    (h : ShortAt P s u d v) : ShortAt Q (state π s) u d v := by
  obtain ⟨w,r,a,b,c,k⟩ := h
  obtain ⟨x,y,z⟩ := stats π w
  exact ⟨_,exec sub (run π r),x.trans a,y.trans b,fun eq => z.trans (c eq),by simpa using k⟩

#print axioms transfer
end MalkisPermute
