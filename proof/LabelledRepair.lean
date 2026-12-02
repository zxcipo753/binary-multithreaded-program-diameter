import LabelledSwap
import MonotonePrograms

namespace MalkisRepair
open MalkisReplay MalkisLedger MalkisLabelled MalkisSwap MalkisTrace MalkisFlux MalkisProjection
open MalkisReplace MalkisMeaning MalkisAnchor MalkisMachine MalkisDecode MalkisDiameter

def need {n} (w : List (Event n)) := decide (0 < count w true true)

def ready {n} (F : Answer) (R : MalkisTrace.Program) (s : Config) (w : List (Event n)) :=
  plain F R s (need w) (count w false true) (count w true false)

def normal {n} (F : Answer) (P : Native n) (t : Full n) :=
  ∃ c : Index n, ∃ w, Book P t (member c) w ∧ ready F (subprog c P) (projectState c t) w

theorem count_perm {n} {l r : List (Event n)} (h : l.Perm r) (a b) : count l a b=count r a b :=
  List.perm_iff_count.mp (h.map kind) (a,b)

theorem ready_perm {n F R s} {l r : List (Event n)} (h : l.Perm r) :
    ready F R s l ↔ ready F R s r := by simp only [ready,need,count_perm h]

theorem insert_iff {n F P s} (e : Event n) (w : List (Event n)) :
    ready F P s (e::w) ↔
      add F P s (need w) (count w false true) (count w true false) (e.before,e.after) := by
  obtain ⟨actor,⟨a,b⟩,c,d⟩ := e
  cases a <;> cases c <;> simp [ready,add,count,need,kind,List.count_cons]

theorem ready_mono {n F} (checks : Checked F) {P Q s} {w : List (Event n)}
    (sub : ∀ i e, P i e → Q i e) (h : ready F P s w) : ready F Q s w :=
  (plain_iff checks ..).mpr (monoSupport sub ((plain_iff checks ..).mp h))

theorem restore {n F P t} (c : Index n) (j : Fin n) (w : List (Event n)) (R : Edge → Prop)
    (outside : ¬ member c j) (book : Book P t (fun k => member c k ∨ k=j) w)
    (allow : ∀ e, R e → P j e.1 e.2) (checks : Checked F) {Q}
    (sub : ∀ i e, Q i e → subprog c P i e)
    (h : demoted F Q (projectState c t) (need w) (count w false true) (count w true false) R (t.2 j)) :
    normal F P t := by
  rcases h with ⟨idle,run⟩|⟨e,ok,ne,src,dst,run⟩
  · exact ⟨c,w,book.idle idle,ready_mono checks sub run⟩
  · let a : Event n := ⟨j,e.1,e.2⟩
    exact ⟨c,a::w,book.insert outside (allow e ok) src dst ne,
      ready_mono checks sub ((insert_iff a w).mpr run)⟩

theorem different {n} {P : Native n} {x : Fin n} {s t : Full n} (act : Acts P x s t) :
    (s.1,s.2 x)≠(t.1,t.2 x) := by
  intro eq
  apply act.2.2
  refine Prod.ext (congrArg (fun z : Bool × Bool => z.1) eq) (funext fun j => ?_)
  by_cases h : j=x
  · subst j; exact congrArg Prod.snd eq
  · exact act.2.1 j h

abbrev AllRepairs (F : Answer) := ∀ u d P v l e f,
  e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 → obligation F P u d v l e f

/-- The unrestricted replacement implication repairs a genuine second use.
The exchanged controller receives exactly the two allowed edges of the
offending actor, then is embedded in its actual local rule relation. -/
theorem second_use {n F} (checks : Checked F) (all : AllRepairs F) {P : Native n} {s t : Full n}
    {c : Index n} {x : Fin n} (out : ¬ member c x) (act : Acts P x s t)
    {tickets : List (Event n)} (bk : Book P s (member c) tickets)
    (prev : ready F (subprog c P) (projectState c s) tickets) (used : x∈tickets.map Event.actor) :
    normal F P t := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp used
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  let w := a++b
  have perm : (a++e::b).Perm (e::w) := List.perm_middle
  have top := bk.permute perm
  obtain ⟨enabled,src,dst,ne⟩ := top.valid e (.head _)
  let f : Edge := ((s.1,s.2 e.actor),(t.1,t.2 e.actor))
  let R := subprog c P
  have run := (insert_iff e w).mp ((ready_perm perm).mp prev)
  have imp := all (count w false true) (count w true false) R (need w) (projectState c s).2
    (e.before,e.after) f ne (different act) src dst
  have book := top.drop
  have stable : ∀ j, ¬ (member c j ∨ j=e.actor) → s.2 j=t.2 j :=
    fun j hj => act.2.1 j (fun eq => hj (.inr eq))
  rcases imp run with keep|⟨i,swapped⟩
  · have allow : ∀ q, two (e.before,e.after) f q → P e.actor q.1 q.2 := by
      intro q h
      rcases h with rfl|rfl
      · exact enabled
      · exact act.1
    apply restore c e.actor w (two (e.before,e.after) f) out
      (book.change (fun _ => Iff.rfl) stable) allow checks (fun _ _ h => h)
    have eq : projectState c t=(t.1,(projectState c s).2) :=
      Prod.ext rfl (project_unchanged out act).symm
    rw [eq]; exact keep
  · have endEq := swapped_state (i:=i) out act
    have localEq : (projectState c s).2 i=t.2 (c i) :=
      act.2.1 (c i) (fun eq => out ⟨i,eq⟩)
    apply restore (swap c i e.actor) (c i) w (R i) (outside_old out)
      (book.change (exempt_eq out) stable) (fun _ h => h) checks
      (swapRules (e:=(e.before,e.after)) (f:=f) i out enabled act.1)
    rw [endEq,← localEq]
    exact swapped

#print axioms second_use
end MalkisRepair
