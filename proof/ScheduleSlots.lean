import TicketReplay
import AnchorBridge

/-! Recovering the order of labelled operations from a three-controller trace. -/
namespace MalkisSlots
open MalkisTrace MalkisFlux MalkisReplay MalkisTickets MalkisAnchor

abbrev BitStep := Bool × Bool
abbrev CoreOp := I × Edge
abbrev Slot := CoreOp ⊕ BitStep

def left {α β : Type} (w : List (α ⊕ β)) := w.filterMap Sum.getLeft?
def shared : Slot → BitStep
  | .inl (_,e) => (e.1.1,e.2.1)
  | .inr b => b
def slot : Move → Slot
  | .core i e => .inl (i,e)
  | .up => .inr (false,true)
  | .down => .inr (true,false)

def privateSteps (i : I) (w : List CoreOp) : List BitStep :=
  w.filterMap fun (j,e) => if i=j then some (e.1.2,e.2.2) else none

theorem words {P s t w} (r : Exec P s w t) :
    chain s.1 ((w.map slot).map shared) t.1 ∧
    ∀ i, chain (s.2 i) (privateSteps i (left (w.map slot))) (t.2 i) := by
  induction r with
  | nil s => exact ⟨rfl,fun _ => rfl⟩
  | @cons s m t a w step tail ih =>
    obtain ⟨g,l⟩ := ih
    cases step with
    | up | down => exact ⟨⟨rfl,g⟩,l⟩
    | inner s j dest good =>
      refine ⟨⟨rfl,g⟩,fun i => ?_⟩
      by_cases h : i=j
      · subst j; simpa [left,privateSteps,slot,entry,place,chain] using l i
      · simpa [left,privateSteps,slot,place,h] using l i

theorem count_slots (w : List Move) (a b : Bool) :
    (right (w.map slot)).count (a,b) =
      (if a=b then 0 else if a then downs w else ups w) := by
  induction w with
  | nil => cases a <;> cases b <;> rfl
  | cons m w ih =>
    cases m <;> cases a <;> cases b <;>
      simp_all [right,slot,ups,downs,List.count_cons,List.filterMap_cons,Sum.getRight?]

theorem visit_slots (w : List Move) :
    hitsOne false ((w.map slot).map shared)=visited w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    cases m <;> simp_all [hitsOne,visited,arrives,slot,shared,Function.comp_def]

def neutral (n : Nat) (g : Bool) : List Slot := List.replicate n (.inr (g,g))

theorem pad {P s t w} (run : Exec P (false,s) w t) (zeros ones : Nat)
    (needed : 0 < ones → visited w=true) :
    ∃ h : List Slot,
      chain false (h.map shared) t.1 ∧ left h=left (w.map slot) ∧
      h.length=w.length+zeros+ones ∧
      ∀ a b : Bool, (right h).count (a,b)=
        (if a=b then (if a then ones else zeros) else if a then downs w else ups w) := by
  obtain ⟨x,y,xy,whole⟩ := insert_all_neutrals (words run).1 zeros ones
    (fun h => (visit_slots w).trans (needed h))
  obtain ⟨l,r,split,lmap,rmap⟩ := List.map_eq_append_iff.mp xy
  let h := neutral zeros false ++ l ++ neutral ones true ++ r
  refine ⟨h,?_,?_,?_,?_⟩
  · simpa [h,neutral,lmap,rmap,shared] using whole
  · simp [h,split,left,neutral,List.filterMap_replicate]
  · have len := congrArg List.length split
    simp at len
    simp [h,neutral]; omega
  · intro a b
    have counts := count_slots w a b
    rw [split] at counts
    cases a <;> cases b <;>
      simp [h,neutral,right,List.filterMap_replicate,List.count_replicate] at counts ⊢ <;> omega

#print axioms words
#print axioms pad
end MalkisSlots
