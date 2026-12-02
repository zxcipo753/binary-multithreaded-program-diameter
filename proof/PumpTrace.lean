import FluxPump

/-! A pumping cycle can be inserted at a position of a concrete three-controller
trace, retaining all of its old moves and endpoints. -/
namespace MalkisTrace
open MalkisFlux
abbrev I := Fin 3
abbrev Config := Bool × (I → Bool)
abbrev Program := I → Edge → Prop
inductive Move where
  | core (i : I) (e : Edge)
  | up
  | down
  deriving DecidableEq

def ups : List Move → Nat := List.count .up
def downs : List Move → Nat := List.count .down

def entry (s : Config) (i : I) : State := (s.1,s.2 i)
def place (s : Config) (i : I) (t : State) : Config := (t.1,Function.update s.2 i t.2)

inductive Legal (P : Program) : Config → Move → Config → Prop
  | inner (s) (i) (t) : P i (entry s i,t) →
      Legal P s (.core i (entry s i,t)) (place s i t)
  | up (x) : Legal P (false,x) .up (true,x)
  | down (x) : Legal P (true,x) .down (false,x)

inductive Exec (P : Program) : Config → List Move → Config → Prop
  | nil (s) : Exec P s [] s
  | cons {s t v a w} : Legal P s a t → Exec P t w v → Exec P s (a::w) v

theorem Exec.append {P s t v a b} (p : Exec P s a t) (q : Exec P t b v) :
    Exec P s (a++b) v := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

def localEdges (i : I) (w : List Move) : List Edge :=
  w.filterMap (fun | .core j e => if i=j then some e else none | _ => none)

theorem local_mem {i e w} : e∈localEdges i w ↔ Move.core i e∈w := by
  induction w with
  | nil => simp [localEdges]
  | cons a w ih =>
    cases a with
    | up | down => simpa [localEdges] using ih
    | core j f =>
      by_cases h : i=j
      · subst j; simpa [localEdges] using (or_congr Iff.rfl ih : (e=f ∨ _) ↔ (e=f ∨ _))
      · simp [localEdges,h] at ih ⊢; tauto

def total (E : List Edge) := (E.map flux).sum

theorem allow {P s t w} (p : Exec P s w t) {i e} (h : Move.core i e∈w) : P i e := by
  induction p with
  | nil => simp at h
  | cons edge _ ih =>
    rcases List.mem_cons.mp h with h|h
    · subst_vars; cases edge; assumption
    · exact ih h

theorem Walk.monoRule {E F : LocalRule} (sub : ∀ a b z, E a b z → F a b z)
    {s t w} (p : Walk E s t w) : Walk F s t w := by
  induction p with
  | nil s => exact .nil s
  | cons h _ ih => exact .cons (sub _ _ _ h) ih

theorem recorded_cons (a) {E : List Edge} {p q z} (h : recorded E p q z) :
    recorded (a::E) p q z := by
  obtain ⟨e,he,rest⟩ := h
  exact ⟨e,List.mem_cons_of_mem _ he,rest⟩

theorem projected {P s t w} (run : Exec P s w t) (i : I) :
    Walk (recorded (localEdges i w)) (s.2 i) (t.2 i) (total (localEdges i w)) := by
  induction run with
  | nil => exact .nil _
  | @cons s mid t a w single tail ih =>
    cases single with
    | up | down => exact ih
    | inner s j dest enabled =>
      by_cases eq : i=j
      · subst j
        let e := (entry s i,dest)
        have lifted := Walk.monoRule (fun _ _ _ => recorded_cons e) ih
        have first : recorded (e::localEdges i w) (s.2 i) dest.2 (flux e) :=
          ⟨e,List.mem_cons_self ..,rfl,rfl,rfl⟩
        simpa [localEdges,total,place,e] using
          (Walk.cons first (by simpa [place] using lifted) :
            Walk (recorded (e::localEdges i w)) (s.2 i) (t.2 i) (flux e+total (localEdges i w)))
      · simpa [localEdges,place,eq] using ih

theorem budget {P s t w} (p : Exec P s w t) :
    total (localEdges 0 w) + total (localEdges 1 w) + total (localEdges 2 w) =
      (ups w : Int) - downs w + s.1.toNat - t.1.toNat := by
  induction p with
  | nil => simp [localEdges,total,ups,downs]
  | @cons s mid t a w one tail ih =>
    cases one with
    | up | down =>
      simp [localEdges,ups,downs] at ih ⊢ <;> omega
    | inner s j dest enabled =>
      fin_cases j <;>
        simp [localEdges,ups,downs,total,entry,place,flux] at ih ⊢ <;> omega

theorem available {P s t w} (p : Exec P s w t) (large : downs w+5≤ups w) :
    ∃ i e, Move.core i e ∈ w ∧ ∃ k≤6, PumpPath (localEdges i w) e.1 e.1 2 k := by
  have agg := budget p
  have eq : s.1.toNat ≤ 1 ∧ t.1.toNat ≤ 1 := by
    cases s.1 <;> cases t.1 <;> decide
  have high : (2≤total (localEdges 0 w)) ∨ (2≤total (localEdges 1 w)) ∨
      (2≤total (localEdges 2 w)) := by omega
  have use (i : I) (h : 2≤total (localEdges i w)) := anchored (projected p i) h
  rcases high with h|h|h
  all_goals first | obtain ⟨e,mem,k,b,path⟩ := use _ h
  all_goals exact ⟨_,e,local_mem.mp mem,k,b,path⟩

theorem entry_place (s : Config) (i : I) : place s i (entry s i)=s := by
  exact Prod.ext rfl (by funext j; by_cases h : j=i <;> simp [place,entry,h])

theorem putTwice (s : Config) (i : I) (a b : State) :
    place (place s i a) i b = place s i b := by simp [place]

theorem realizeCycle {P i E a b u k} (run : PumpPath E a b u k) (s : Config)
    (allowed : ∀ e∈E, P i e) : ∃ w, Exec P (place s i a) w (place s i b) ∧
      ups w=u ∧ downs w=0 ∧ w.length=k := by
  induction run with
  | nil => exact ⟨[],.nil _,rfl,rfl,rfl⟩
  | @core a t b workers n mem _ ih =>
    obtain ⟨w,tail,uw,dw,len⟩ := ih
    have one : Legal P (place s i a) (.core i (a,t)) (place s i t) := by
      have same : entry (place s i a) i=a := by simp [place,entry]
      have h : P i (entry (place s i a) i,t) := by simpa only [same] using allowed _ mem
      simpa only [same,putTwice] using (Legal.inner (place s i a) i t h)
    exact ⟨_,.cons one tail,by simpa [ups] using uw,by simpa [downs] using dw,by simp [len]⟩
  | @up l b workers n _ ih =>
    obtain ⟨w,tail,uw,dw,len⟩ := ih
    exact ⟨_,.cons (.up _) tail,by simp [ups] at uw ⊢; omega,by simpa [downs] using dw,by simp [len]⟩

theorem splice_at {P s t w i e} (p : Exec P s w t) (h : Move.core i e∈w)
    {B : Nat} (loop : ∀ x : Config, entry x i=e.1 →
      ∃ c, Exec P x c x ∧ ups c=2 ∧ downs c=0 ∧ c.length≤B) :
    ∃ v, Exec P s v t ∧ ups v=ups w+2 ∧ downs v=downs w ∧ v.length≤w.length+B := by
  induction p with
  | nil => simp at h
  | @cons s mid dest a w one rest ih =>
    rcases List.mem_cons.mp h with hit|later
    · cases hit
      have start : entry s i=e.1 := by cases one; rfl
      obtain ⟨c,cycle,cu,cd,cl⟩ := loop s start
      refine ⟨_,cycle.append (.cons one rest),?_,?_,?_⟩
      · simp [ups] at cu ⊢; omega
      · simp [downs] at cd ⊢; omega
      · simp; omega
    · obtain ⟨v,newRun,vu,vd,vl⟩ := ih later
      refine ⟨_,.cons one newRun,?_,?_,?_⟩
      · simp [ups,List.count_cons] at vu ⊢; omega
      · simp [downs,List.count_cons] at vd ⊢; omega
      · simp; omega

theorem pumpUp {P s t w} (run : Exec P s w t) (large : downs w+5≤ups w) :
    ∃ v, Exec P s v t ∧ ups v=ups w+2 ∧ downs v=downs w ∧ v.length≤w.length+6 := by
  obtain ⟨i,e,mem,k,b,small⟩ := available run large
  apply splice_at run mem
  intro x here
  obtain ⟨v,walk,vu,vd,vl⟩ := realizeCycle small x (fun e h => allow run (local_mem.mp h))
  rw [←here,entry_place] at walk
  exact ⟨v,walk,vu,vd,vl ▸ b⟩

def flipS (s : State) : State := (!s.1,s.2)
def flipE (e : Edge) : Edge := (flipS e.1,flipS e.2)
def flipP (P : Program) : Program := fun i e => P i (flipE e)
def flipC (s : Config) : Config := (!s.1,s.2)
def flipM : Move → Move
  | .core i e => .core i (flipE e)
  | .up => .down
  | .down => .up

@[simp] theorem unflipS (s : State) : flipS (flipS s)=s := by simp [flipS]
@[simp] theorem unflipE (e : Edge) : flipE (flipE e)=e := by simp [flipE]
@[simp] theorem unflipP (P : Program) : flipP (flipP P)=P := by funext i e; simp [flipP]
@[simp] theorem unflipC (s : Config) : flipC (flipC s)=s := by simp [flipC]

theorem reflect {P s t w} (run : Exec P s w t) :
    Exec (flipP P) (flipC s) (w.map flipM) (flipC t) := by
  induction run with
  | nil => exact .nil _
  | @cons s mid t a w e _ ih =>
    apply Exec.cons _ ih
    cases e with
    | up => exact .down _
    | down => exact .up _
    | inner s i dest ok =>
      apply Legal.inner
      simpa [flipP,flipE,flipS,entry,flipC] using ok

theorem reflected_counts (w : List Move) :
    ups (w.map flipM)=downs w ∧ downs (w.map flipM)=ups w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    cases a <;> simp [ups,downs,flipM] at ih ⊢ <;> omega

theorem pumpDown {P s t w} (run : Exec P s w t) (large : ups w+5≤downs w) :
    ∃ v, Exec P s v t ∧ downs v=downs w+2 ∧ ups v=ups w ∧ v.length≤w.length+6 := by
  obtain ⟨us,ds⟩ := reflected_counts w
  obtain ⟨v,path,vu,vd,vl⟩ := pumpUp (reflect run) (by omega)
  obtain ⟨a,b⟩ := reflected_counts v
  refine ⟨v.map flipM,by simpa using reflect path,by omega,by omega,?_⟩
  simpa using vl

#print axioms pumpDown
#print axioms pumpUp
#print axioms available
end MalkisTrace
