import RegistryGrid

namespace MalkisInterface
open MalkisTrace MalkisAnchor MalkisFinite MalkisMeaning MalkisReplace MalkisCounters
open MalkisInclusion MalkisBDDData MalkisEncoding MalkisGrid MalkisRegistered
open OMA.S_oeis_a290642

/-- A visit flag carries extra information only when both worker counts are
zero and the final shared state is false. A flip or a true endpoint supplies
the visit automatically. -/
def table : Answer := fun P p s v =>
  copies (fun u d => grid P (u,d)) p.1 p.2 s false ∧
    (v=true → p=(0,0) → s.1=false → grid P (0,0) s true)

theorem clip_fix (a : Nat) : clip 5 (clip 5 a)=clip 5 a := by
  unfold clip; split_ifs <;> omega

theorem fold_fix (u d : Nat) :
    fold 5 (fold 5 u d).1 (fold 5 u d).2=fold 5 u d := by
  rcases le_total d u with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [major,clip_fix]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [minor,clip_fix]

theorem twice (P s u d) : copies (fun a b => table P (a,b)) u d s false ↔
    copies (fun a b => grid P (a,b)) u d s false := by
  simp [copies,table,fold_fix]

theorem worker (P m) (hm : m ≤ 3) (h) (hh : h ≤ 7) :
    folded_step (fun a b => table P (a,b)) (m+h) m ∧
    folded_step (fun a b => table P (a,b)) m (m+h) := by
  simpa only [folded_step,twice] using all_workers P m hm h hh

theorem unbounded_step (P u d) : folded_step (fun a b => grid P (a,b)) u d := by
  obtain ⟨m,hm,h,hh,ok|ok⟩ := covers u d
  · have w := (all_workers P m hm h hh).1
    simpa only [folded_step,copies,ok.1,ok.2.1,ok.2.2] using w
  · have w := (all_workers P m hm h hh).2
    simpa only [folded_step,copies,ok.1,ok.2.1,ok.2.2] using w

theorem start (P : MalkisTrace.Program) : table P (0,0) (false,initial) false := by
  constructor
  · have root : index 0 0 (stateIndex (false,initial)) 0=1 := by decide
    change eval (mask P).testBit (index 0 0 (stateIndex (false,initial)) 0)=true
    rw [root]; exact (MalkisRefs.canonicalModel (mask P).testBit).2.1
  · simp

abbrev CoreChecks := ∀ (P : MalkisTrace.Program) u, u ≤ 9 → ∀ d, d ≤ 9 →
  ∀ s t v, Core P s t → table P (u,d) s v → table P (u,d) t (v || t.1)

theorem forward (core : CoreChecks) (P) : Forward P initial (fun a b => table P (a,b)) := by
  refine ⟨start P,core P,?_,?_,?_⟩
  · intro u hu d hd l v src
    exact ⟨((unbounded_step P u d) l).1 src.1,by simp⟩
  · intro u hu d hd l v src
    exact ⟨((unbounded_step P u d) l).2 src.1,by simp⟩
  · intro u hu d hd s h
    exact ⟨h.1,by simp⟩

abbrev WitnessChecks := ∀ P u, u ≤ 9 → ∀ d, d ≤ 9 → ∀ t v,
  table P (u,d) t v → boundedSupport P initial t u d v (limit u d v)

abbrev ReplacementChecks := ∀ m ≤ 3, ∀ h ≤ 7, ∀ P v l e f,
  e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 →
  obligation table P (m+h) m v l e f ∧ obligation table P m (m+h) v l e f

theorem registered (core : CoreChecks) (distances : WitnessChecks) (repair : ReplacementChecks) :
    ∀ n : Nat, 5 ≤ n → IsGreatest (AttainableLengths n) (3*n) :=
  registered_of_finite ⟨forward core,distances,worker⟩ repair

#print axioms registered
end MalkisInterface
