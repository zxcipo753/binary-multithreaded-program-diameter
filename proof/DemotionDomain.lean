import CounterMachine
import PumpTrace

/-! All choices in the replacement implication. A shared-neutral outside
edge requests a visit when its input is one. If a flip occurs, a visit to
one already follows from the trace, so the extra requirement can be dropped. -/
namespace MalkisReplace
open MalkisTrace MalkisFlux MalkisCounters

abbrev Answer := Program → (Nat × Nat) → Config → Bool → Prop

def query (F : Answer) (P : Program) (s : Config) (v : Bool) (p : Nat × Nat) :=
  F P p s (if p=(0,0) then v else false)

def plain (F : Answer) (P : Program) (s : Config) (v : Bool) (u d : Nat) :=
  query F P s v (fold 5 u d)

def add (F : Answer) (P : Program) (s : Config) (v : Bool) (u d : Nat) (e : Edge) :=
  match e.1.1,e.2.1 with
  | false,false => plain F P s v u d
  | true,true => plain F P s true u d
  | false,true => plain F P s v (u+1) d
  | true,false => plain F P s v u (d+1)

def demoted (F : Answer) (P : Program) (s : Config) (v : Bool) (u d : Nat)
    (R : Edge → Prop) (out : Bool) :=
  (out=false ∧ plain F P s v u d) ∨
    ∃ e : Edge, R e ∧ e.1≠e.2 ∧ e.1.2=false ∧ e.2.2=out ∧ add F P s v u d e

def two (e f : Edge) := fun x => x=e ∨ x=f

def obligation (F : Answer) (P : Program) (u d : Nat) (v : Bool) (l : I → Bool)
    (e f : Edge) : Prop :=
  add F P (f.1.1,l) v u d e →
    demoted F P (f.2.1,l) v u d (two e f) f.2.2 ∨
    ∃ i : I, demoted F (Function.update P i (two e f))
      (f.2.1,Function.update l i f.2.2) v u d (P i) (l i)

theorem add_agrees {u d a b} (same : QueriesAgree u d a b) (F P s v e) :
    add F P s v a b e ↔ add F P s v u d e := by
  obtain ⟨⟨x,l⟩,y,k⟩ := e
  cases x <;> cases y <;> simp only [add,plain,same.1,same.2.1,same.2.2]

theorem demoted_agrees {u d a b} (same : QueriesAgree u d a b) (F P s v R o) :
    demoted F P s v a b R o ↔ demoted F P s v u d R o := by
  simp only [demoted,plain,same.1,add_agrees same]

theorem finite_to_all {F : Answer} (finite : ∀ m≤3, ∀ h≤7, ∀ P v l e f,
    e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 →
    obligation F P (m+h) m v l e f ∧ obligation F P m (m+h) v l e f) :
    ∀ u d P v l e f, e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 →
      obligation F P u d v l e f := by
  intro u d P v l e f ne nf init mid
  obtain ⟨m,bm,h,bh,a|a⟩ := covers u d
  · simpa only [obligation,add_agrees a,demoted_agrees a] using
      (finite m bm h bh P v l e f ne nf init mid).1
  · simpa only [obligation,add_agrees a,demoted_agrees a] using
      (finite m bm h bh P v l e f ne nf init mid).2

theorem drop_plain {F P s u d} (v : Bool) (pos : 0<u+d) :
    plain F P s v u d ↔ plain F P s false u d := by
  have folded := MalkisMachine.folded_pos pos
  have nz : fold 5 u d≠(0,0) := by
    intro h
    simp [h] at folded
  simp [plain,query,nz]

theorem drop_add {F P s u d} (v : Bool) (e : Edge) (pos : 0<u+d) :
    add F P s v u d e ↔ add F P s false u d e := by
  obtain ⟨⟨x,l⟩,y,k⟩ := e
  cases x <;> cases y
  · exact drop_plain v pos
  · exact drop_plain v (by omega)
  · exact drop_plain v (by omega)
  · rfl

theorem drop_demoted {F P s u d R o} (v : Bool) (pos : 0<u+d) :
    demoted F P s v u d R o ↔ demoted F P s false u d R o := by
  unfold demoted
  apply or_congr (and_congr_right (fun _ => drop_plain v pos))
  apply exists_congr
  intro e
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => and_congr_right (fun _ => drop_add v e pos))))

theorem drop_obligation {F P u d l e f} (v : Bool) (pos : 0<u+d) :
    obligation F P u d v l e f ↔ obligation F P u d false l e f := by
  unfold obligation
  simp only [drop_add v e pos,drop_demoted v pos]

#print axioms drop_obligation
#print axioms finite_to_all
end MalkisReplace
