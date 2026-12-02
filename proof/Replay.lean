import OMAStatements.S_oeis_a290642

/-! Replaying labelled events after reordering them in the shared/private model. -/
namespace MalkisReplay
open OMA.S_oeis_a290642

structure Event (n : Nat) where
  actor : Fin n
  before : Bool × Bool
  after : Bool × Bool

def chain (x : Bool) : List (Bool × Bool) → Bool → Prop
  | [], y => x=y
  | (a,b)::w, y => x=a ∧ chain b w y

def globalWord {n} (w : List (Event n)) :=
  w.map (fun e => (e.before.1,e.after.1))

def privateWord {n} (i : Fin n) (w : List (Event n)) :=
  w.filterMap (fun e => if e.actor=i then some (e.before.2,e.after.2) else none)

def permits {n} (P : Program n) (w : List (Event n)) :=
  ∀ e ∈ w, P e.actor e.before e.after

def Compatible {n} (P : Program n) (s t : State n) (w : List (Event n)) :=
  permits P w ∧ chain s.1 (globalWord w) t.1 ∧ ∀ i, chain (s.2 i) (privateWord i w) (t.2 i)

theorem replay {n} {P : Program n} {s t : State n} {w : List (Event n)}
    (h : Compatible P s t w) : PathLength P w.length s t := by
  induction w generalizing s with
  | nil =>
    obtain ⟨_,hg,hl⟩ := h
    exact Prod.ext hg (funext (fun j => hl j))
  | cons e w ih =>
    obtain ⟨per,⟨hg,gw⟩,localOK⟩ := h
    have own : s.2 e.actor=e.before.2 ∧ chain e.after.2 (privateWord e.actor w) (t.2 e.actor) := by
      simpa [privateWord,chain] using localOK e.actor
    let u : State n := (e.after.1,Function.update s.2 e.actor e.after.2)
    refine ⟨u,⟨e.actor,?_,?_⟩,ih ?_⟩
    · have src : (s.1,s.2 e.actor)=e.before := Prod.ext hg own.1
      simpa [u,src] using per e (List.mem_cons_self ..)
    · intro j hj; simp [u,hj]
    · refine ⟨fun f hf => per f (List.mem_cons_of_mem _ hf),gw,?_⟩
      intro j
      by_cases hj : j=e.actor
      · subst j; simpa [u] using own.2
      · simpa [u,privateWord,hj,Ne.symm hj] using localOK j

theorem record {n} {P : Program n} {s t : State n} {k}
    (p : PathLength P k s t) : ∃ w, w.length=k ∧ Compatible P s t w := by
  induction k generalizing s with
  | zero =>
    change s=t at p
    subst t
    exact ⟨[],rfl,by simp [Compatible,permits,globalWord,privateWord,chain]⟩
  | succ k ih =>
    obtain ⟨u,⟨i,edge,other⟩,tail⟩ := p
    obtain ⟨w,len,per,g,loc⟩ := ih tail
    let e : Event n := ⟨i,(s.1,s.2 i),(u.1,u.2 i)⟩
    refine ⟨e::w,by simp [len],?_,⟨rfl,g⟩,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with h|h
      · subst x; exact edge
      · exact per x h
    · intro j
      by_cases hj : j=i
      · subst j; simpa [e,privateWord,chain] using loc i
      · simpa [e,privateWord,hj,Ne.symm hj,other j hj] using loc j

theorem permSmall {β} {xs ys : List β} (h : xs.Perm ys) (short : xs.length≤1) : xs=ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons c rest => have := h.length_eq; simp at this
  | cons b xs =>
    cases xs with
    | nil => exact (List.perm_singleton.mp h.symm).symm
    | cons c rest => simp at short

theorem reorder {n} {P : Program n} {s t : State n} {w w' : List (Event n)}
    (run : Compatible P s t w) (perm : w.Perm w')
    (shared : chain s.1 (globalWord w') t.1) (C : Finset (Fin n))
    (same : ∀ i ∈ C, privateWord i w = privateWord i w')
    (single : ∀ i ∉ C, (privateWord i w).length ≤ 1) : PathLength P w'.length s t := by
  obtain ⟨allowed,_,individual⟩ := run
  refine replay ⟨fun e he => allowed e (perm.mem_iff.mpr he),shared,?_⟩
  intro i
  have agree : privateWord i w = privateWord i w' := by
    by_cases h : i∈C
    · exact same i h
    · exact permSmall (perm.filterMap _) (single i h)
  simpa only [←agree] using individual i

#print axioms replay
#print axioms record
#print axioms reorder
end MalkisReplay
