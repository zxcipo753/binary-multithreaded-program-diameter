import ProjectProgram
import ScheduleSlots

/-! Reconstruct a path of the registered program using the actual labels of
the one-use threads. The external events may occur in any permissible order. -/
namespace MalkisDecode
open MalkisReplay MalkisTickets MalkisSlots MalkisTrace MalkisProjection MalkisAnchor
open OMA.S_oeis_a290642

def kind {n} (e : Event n) := (e.before.1,e.after.1)
abbrev Mark (n : Nat) := CoreOp ⊕ Event n

def unpack {n} (f : Index n) : Mark n → Event n
  | .inl (i,e) => ⟨f i,e.1,e.2⟩
  | .inr e => e

theorem sharedWord {n} (f : Index n) (w : List (Mark n)) :
    globalWord (w.map (unpack f))=(w.map (Sum.map id kind)).map shared := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> exact congrArg (List.cons _) ih

theorem leftMap {n} (w : List (Mark n)) :
    left (w.map (Sum.map id kind))=left w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl x => exact congrArg (List.cons _) ih
    | inr x => exact ih

def outside {n} (f : Index n) (w : List (Event n)) :=
  ∀ e ∈ w, ∀ i, e.actor≠f i

theorem corePrivate {n} (f : Index n) (w : List (Mark n)) (i : I)
    (disjoint : outside f (right w)) :
    privateWord (f i) (w.map (unpack f))=privateSteps i (left w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : outside f (right w) := fun e he j =>
      disjoint e (by cases a <;> simp_all [right,List.filterMap_cons,Sum.getRight?]) j
    specialize ih h
    cases a with
    | inl op =>
      obtain ⟨j,e⟩ := op
      by_cases eq : i=j
      · subst j; simpa [left,privateWord,privateSteps,unpack,List.filterMap_cons,Sum.getLeft?] using ih
      · have ne : f j≠f i := fun x => eq (f.injective x.symm)
        simpa [left,privateWord,privateSteps,unpack,List.filterMap_cons,eq,ne,Sum.getLeft?] using ih
    | inr e =>
      have ne := disjoint e (.head _) i
      simpa [left,privateWord,unpack,List.filterMap_cons,ne,Sum.getLeft?] using ih

theorem externalPrivate {n} (f : Index n) (w : List (Mark n)) (j : Fin n)
    (hout : ∀ i, f i≠j) :
    privateWord j (w.map (unpack f))=privateWord j (right w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl op =>
      obtain ⟨i,e⟩ := op
      simpa [privateWord,right,unpack,List.filterMap_cons,hout,Sum.getRight?] using ih
    | inr e =>
      by_cases h : e.actor=j <;>
        simp_all [privateWord,right,unpack,List.filterMap_cons,h,Sum.getRight?]

theorem coreAllowed {P s t w} (r : Exec P s w t) (x : CoreOp)
    (mem : x∈left (w.map slot)) : P x.1 x.2 := by
  apply allow r
  obtain ⟨a,ha,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  cases b with
  | core i e => have eq : (i,e)=x := Option.some.inj h; exact eq ▸ hb
  | up | down => contradiction

/-- A compressed run and distinct, privately compatible outsider tickets yield
a path on the original labelled state space, with exactly one extra step per
neutral ticket. -/
theorem decode {n} {P : OMA.S_oeis_a290642.Program n} (f : Index n)
    {s t : OMA.S_oeis_a290642.State n} (start : s.1=false)
    {w : List Move} (run : Exec (subprog f P) (projectState f s) w (projectState f t))
    (tickets : List (Event n)) (away : outside f tickets) (per : permits P tickets)
    (priv : ∀ j, (∀ i, f i≠j) →
      (privateWord j tickets).length ≤ 1 ∧ chain (s.2 j) (privateWord j tickets) (t.2 j))
    (hu : (tickets.map kind).count (false,true)=ups w)
    (hd : (tickets.map kind).count (true,false)=downs w)
    (hv : 0 < (tickets.map kind).count (true,true) → visited w=true) :
    PathLength P (w.length+(tickets.map kind).count (false,false)+
      (tickets.map kind).count (true,true)) s t := by
  have beginAt : projectState f s=(false,(projectState f s).2) := Prod.ext start rfl
  obtain ⟨h,sharedOK,cores,length,counts⟩ := pad (beginAt ▸ run)
    ((tickets.map kind).count (false,false)) ((tickets.map kind).count (true,true)) hv
  have matchCounts : (tickets.map kind).Perm (right h) := by
    apply List.perm_iff_count.mpr
    rintro ⟨a,b⟩
    rw [counts]
    cases a <;> cases b
    · rfl
    · exact hu
    · exact hd
    · rfl
  obtain ⟨l,shape,tokens⟩ := fill kind h tickets matchCounts
  have coreList : left l=left (w.map slot) := by rw [← leftMap,shape,cores]
  have lsize := congrArg List.length shape
  have len : (l.map (unpack f)).length=w.length+(tickets.map kind).count (false,false)+
      (tickets.map kind).count (true,true) := by simpa using lsize.trans length
  rw [← len]
  apply replay
  refine ⟨?_,?_,?_⟩
  · rintro _ he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    cases a with
    | inl x =>
      apply coreAllowed run x
      rw [← coreList]
      exact List.mem_filterMap.mpr ⟨.inl x,ha,rfl⟩
    | inr e =>
      apply per e (tokens.mem_iff.mp _)
      exact List.mem_filterMap.mpr ⟨.inr e,ha,rfl⟩
  · rw [sharedWord,shape,start]
    exact sharedOK
  · intro j
    by_cases hj : ∃ i, f i=j
    · obtain ⟨i,rfl⟩ := hj
      rw [corePrivate f l i (fun e he => away e (tokens.mem_iff.mp he)),coreList]
      exact (words run).2 i
    · have out : ∀ i, f i≠j := fun i he => hj ⟨i,he⟩
      obtain ⟨small,ok⟩ := priv j out
      have same : privateWord j tickets=privateWord j (right l) :=
        permSmall (tokens.symm.filterMap _) small
      rwa [externalPrivate f l j out,← same]

#print axioms decode
end MalkisDecode
