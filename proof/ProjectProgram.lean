import Replay
import PumpTrace

/-! Projection of an arbitrary run of the registered program to its three
selected controllers and the shared changes made by all other actors. -/
namespace MalkisProjection
open MalkisReplay MalkisTrace OMA.S_oeis_a290642

abbrev Index (n : Nat) := Fin 3 ↪ Fin n
def projectState {n} (f : Index n) (s : OMA.S_oeis_a290642.State n) : Config :=
  (s.1, fun i => s.2 (f i))
def subprog {n} (f : Index n) (P : OMA.S_oeis_a290642.Program n) : MalkisTrace.Program :=
  fun i e => P (f i) e.1 e.2

noncomputable def action {n} (f : Index n) (e : Event n) : Option Move := by
  classical
  exact if e.before=e.after then none else
    if h : ∃ j, f j=e.actor then some (.core h.choose (e.before,e.after))
    else if e.before.1=e.after.1 then none else if e.before.1 then some .down else some .up

theorem project_one {n} (f : Index n) (P : OMA.S_oeis_a290642.Program n)
    {s t : OMA.S_oeis_a290642.State n} {e : Event n}
    (beginAt : (s.1,s.2 e.actor)=e.before) (endAt : (t.1,t.2 e.actor)=e.after)
    (allowed : P e.actor e.before e.after)
    (others : ∀ j, j≠e.actor → s.2 j=t.2 j) :
    Exec (subprog f P) (projectState f s) (action f e).toList (projectState f t) := by
  classical
  obtain ⟨actor,old,new⟩ := e
  simp only at beginAt endAt allowed others
  subst old; subst new
  unfold action
  split
  next same =>
    have eq : projectState f s = projectState f t := by
      have shared : s.1=t.1 := congrArg (fun z : Bool × Bool => z.1) same
      refine Prod.ext shared (funext (fun i => ?_))
      by_cases a : f i=actor
      · simpa [projectState,a] using congrArg Prod.snd same
      · exact others _ a
    exact eq ▸ Exec.nil _
  split
  next h =>
    let i := h.choose
    have hi : f i=actor := h.choose_spec
    have localOK : subprog f P i (entry (projectState f s) i,(t.1,t.2 actor)) := by
      simpa [subprog,entry,projectState,hi] using allowed
    have finish : place (projectState f s) i (t.1,t.2 actor)=projectState f t := by
      refine Prod.ext rfl (funext (fun j => ?_))
      by_cases a : j=i
      · subst j; simp [place,projectState,hi]
      · have ne : f j≠actor := fun h' => a (f.injective (h'.trans hi.symm))
        simpa [place,projectState,a] using others (f j) ne
    have edge := Legal.inner (projectState f s) i (t.1,t.2 actor) localOK
    rw [finish] at edge
    have pos : entry (projectState f s) i=(s.1,s.2 actor) := by simp [entry,projectState,hi]
    rw [pos] at edge
    exact .cons edge (.nil _)
  next outside =>
    have loc : (projectState f s).2=(projectState f t).2 := by
      funext i
      exact others (f i) (fun h => outside ⟨i,h⟩)
    split
    next agree =>
      exact (Prod.ext agree loc : projectState f s=projectState f t) ▸ Exec.nil _
    next ne =>
      change (fun i => s.2 (f i))=(fun i => t.2 (f i)) at loc
      cases h : s.1 <;> cases g : t.1 <;> simp [h,g] at ne ⊢
      · simpa [projectState,h,g,loc] using
          (Exec.cons (Legal.up (P:=subprog f P) (projectState f s).2) (Exec.nil _))
      · simpa [projectState,h,g,loc] using
          (Exec.cons (Legal.down (P:=subprog f P) (projectState f s).2) (Exec.nil _))

theorem project_run {n} (f : Index n) (P : OMA.S_oeis_a290642.Program n)
    {s t : OMA.S_oeis_a290642.State n} {w : List (Event n)} (run : Compatible P s t w) :
    Exec (subprog f P) (projectState f s) (w.filterMap (action f)) (projectState f t) := by
  induction w generalizing s with
  | nil =>
    have eq := replay run
    change s=t at eq
    exact eq ▸ .nil _
  | cons e w ih =>
    obtain ⟨per,⟨hg,shared⟩,privateOK⟩ := run
    have own : s.2 e.actor=e.before.2 ∧ chain e.after.2 (privateWord e.actor w) (t.2 e.actor) := by
      simpa [privateWord,chain] using privateOK e.actor
    let u : OMA.S_oeis_a290642.State n := (e.after.1,Function.update s.2 e.actor e.after.2)
    have beginAt : (s.1,s.2 e.actor)=e.before := Prod.ext hg own.1
    have endAt : (u.1,u.2 e.actor)=e.after := by simp [u]
    have first := project_one f P beginAt endAt (per e (.head _))
      (fun j h => by simp [u,h])
    have tail : Compatible P u t w := by
      refine ⟨fun a mem => per _ (List.mem_cons_of_mem _ mem),shared,?_⟩
      intro i
      by_cases he : i=e.actor
      · subst i; simpa [u] using own.2
      · simpa [u,privateWord,he,Ne.symm he] using privateOK i
    have whole := first.append (ih tail)
    cases h : action f e <;> simpa [h,List.filterMap_cons] using whole

#print axioms project_run
end MalkisProjection
