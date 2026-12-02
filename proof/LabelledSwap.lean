import ActorLedger
import KernelReduction
import ZeroStart

namespace MalkisSwap
open MalkisTrace MalkisLedger MalkisProjection MalkisReplace MalkisMeaning MalkisAnchor MalkisMachine
open MalkisLabelled MalkisReplay MalkisDecode MalkisFlux MalkisDiameter MalkisZero

def swap {n} (c : Index n) (i : I) (x : Fin n) := c.trans (Equiv.swap (c i) x).toEmbedding
theorem at_slot {n} (c : Index n) (i : I) (x : Fin n) : swap c i x i=x := by simp [swap]
theorem at_other {n} {c : Index n} {i j : I} {x : Fin n} (out : ¬ member c x) (h : j≠i) :
    swap c i x j=c j := by
  exact Equiv.swap_apply_of_ne_of_ne (fun e => h (c.injective e)) (fun e => out ⟨j,e⟩)

theorem outside_old {n} {c : Index n} {i : I} {x : Fin n} (out : ¬ member c x) :
    ¬ member (swap c i x) (c i) := by
  rintro ⟨j,h⟩
  by_cases eq : j=i
  · subst j; rw [at_slot] at h; exact out ⟨i,h.symm⟩
  · rw [at_other out eq] at h; exact eq (c.injective h)

theorem exempt_eq {n} {c : Index n} {i : I} {x : Fin n} (out : ¬ member c x) (j : Fin n) :
    (member c j ∨ j=x) ↔ (member (swap c i x) j ∨ j=c i) := by
  constructor
  · rintro (⟨k,eq⟩|rfl)
    · by_cases h : k=i
      · subst k; exact .inr eq.symm
      · exact .inl ⟨k,(at_other out h).trans eq⟩
    · exact .inl ⟨i,at_slot ..⟩
  · rintro (⟨k,eq⟩|rfl)
    · by_cases h : k=i
      · subst k; rw [at_slot] at eq; exact .inr eq.symm
      · rw [at_other out h] at eq; exact .inl ⟨k,eq⟩
    · exact .inl ⟨i,rfl⟩

theorem project_unchanged {n} {c : Index n} {x : Fin n} {P : Native n} {s t : Full n}
    (out : ¬ member c x) (act : Acts P x s t) :
    (projectState c s).2=(projectState c t).2 := by
  funext j; exact act.2.1 (c j) (fun e => out ⟨j,e⟩)

theorem swapped_state {n} {c : Index n} {i : I} {x : Fin n} {P : Native n} {s t : Full n}
    (out : ¬ member c x) (act : Acts P x s t) : projectState (swap c i x) t =
      (t.1,Function.update (projectState c s).2 i (t.2 x)) := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j=i
  · subst j; simp [projectState,at_slot]
  · simpa [projectState,at_other out h,h] using (congrFun (project_unchanged out act) j).symm

theorem monoSupport {P Q : MalkisTrace.Program} (sub : ∀ i e, P i e → Q i e) {s v u d}
    (p : exactSupport P s v u d) : exactSupport Q s v u d := by
  obtain ⟨b,k,run,ok⟩ := p
  refine ⟨b,k,?_,ok⟩
  clear ok
  induction run with
  | start => exact .start
  | inner _ edge ih =>
    obtain ⟨i,e,one⟩ := edge
    cases one with
    | inner a i dest allow =>
      exact .inner ih ⟨_,_,.inner _ _ _ (sub _ _ allow)⟩
  | up _ ih => exact .up ih
  | down _ ih => exact .down ih

theorem swapRules {n} {P : Native n} {c : Index n} (i : I) {x : Fin n}
    (out : ¬ member c x) {e f : Edge} (a : P x e.1 e.2) (b : P x f.1 f.2) :
    ∀ j q, (Function.update (subprog c P) i (two e f)) j q → subprog (swap c i x) P j q := by
  intro j q h
  by_cases same : j=i
  · subst j; simp only [Function.update_self] at h
    rcases h with rfl|rfl <;> simpa [subprog,at_slot]
  · simpa [Function.update_of_ne same,subprog,at_other out same] using h

#print axioms swapped_state
#print axioms monoSupport
end MalkisSwap
