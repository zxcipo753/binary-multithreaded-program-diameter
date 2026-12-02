import Replay
namespace MalkisTickets

def right {α β : Type} (w : List (α ⊕ β)) := w.filterMap Sum.getRight?

/-- An arbitrary schedule of requested event types can be decorated with the
original labelled outsider tickets, without changing the scheduled core steps. -/
theorem fill {α β γ : Type} (f : β → γ) (schedule : List (α ⊕ γ)) (tickets : List β)
    (same : (tickets.map f).Perm (right schedule)) :
    ∃ w : List (α ⊕ β), w.map (Sum.map id f)=schedule ∧ (right w).Perm tickets := by
  induction schedule generalizing tickets with
  | nil =>
    have empty : tickets=[] := by
      have h := same.length_eq
      simpa [right] using h
    subst tickets
    exact ⟨[],rfl,.nil⟩
  | cons slot sched ih =>
    cases slot with
    | inl a =>
      obtain ⟨w,map,rest⟩ := ih tickets (show (tickets.map f).Perm (right sched) from same)
      exact ⟨.inl a::w,by simp [map],rest⟩
    | inr b =>
      have per : (tickets.map f).Perm (b::right sched) := by simpa [right] using same
      have hb := per.mem_iff.mpr (show b∈b::right sched from .head _)
      obtain ⟨t,mem,ht⟩ := List.mem_map.mp hb
      obtain ⟨a,c,rfl⟩ := List.append_of_mem mem
      have swap : (a++t::c).Perm (t::(a++c)) := List.perm_middle
      have tail : (t::(a++c)).map f |>.Perm (b::right sched) := (swap.map f).symm.trans per
      have small : ((a++c).map f).Perm (right sched) := by
        apply List.Perm.cons_inv (a:=b)
        simpa only [List.map_cons,ht] using tail
      obtain ⟨w,map,rest⟩ := ih _ small
      refine ⟨.inr t::w,by simp [map,ht],?_⟩
      exact (List.Perm.cons t rest).trans swap.symm

open MalkisReplay
theorem chain_append (s : Bool) (a b : List (Bool × Bool)) (t : Bool) :
    chain s (a++b) t ↔ ∃ m, chain s a m ∧ chain m b t := by
  induction a generalizing s with
  | nil => simp [chain]
  | cons h tail ih =>
    obtain ⟨x,y⟩ := h
    simp only [List.cons_append,chain,ih]
    aesop

theorem stationary (g : Bool) (k : Nat) : chain g (List.replicate k (g,g)) g := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ,chain] using ih

/-- Neutral events may be inserted in bulk at any actual visit to the
required shared value. Both endpoint states of the word are preserved. -/
theorem add_neutral {s t g a b} (left : chain s a g) (right : chain g b t) (n : Nat) :
    chain s (a++List.replicate n (g,g)++b) t := by
  apply (chain_append ..).mpr
  exact ⟨g,(chain_append ..).mpr ⟨g,left,stationary g n⟩,right⟩

def hitsOne (s : Bool) (w : List (Bool × Bool)) := s || w.any Prod.snd

theorem split_at_one {s t : Bool} {w : List (Bool × Bool)} (p : chain s w t)
    (seen : hitsOne s w=true) :
    ∃ a b, w=a++b ∧ chain s a true ∧ chain true b t := by
  induction w generalizing s with
  | nil =>
    have start : s=true := by simpa [hitsOne] using seen
    rw [start] at p ⊢
    exact ⟨[],[],rfl,rfl,p⟩
  | cons xy w ih =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨hs,tail⟩ := p
    subst x
    cases s with
    | true => exact ⟨[],_,rfl,rfl,rfl,tail⟩
    | false =>
      have next : hitsOne y w=true := by simpa [hitsOne] using seen
      obtain ⟨a,b,join,ha,hb⟩ := ih tail next
      exact ⟨(false,y)::a,b,by simp [join],⟨rfl,ha⟩,hb⟩

theorem insert_all_neutrals {t : Bool} {w : List (Bool × Bool)}
    (p : chain false w t) (zeros ones : Nat) (needed : 0<ones → hitsOne false w=true) :
    ∃ a b, w=a++b ∧
      chain false (List.replicate zeros (false,false)++a++List.replicate ones (true,true)++b) t := by
  cases ones with
  | zero =>
    refine ⟨[],w,rfl,?_⟩
    simpa using (chain_append false _ w t).mpr ⟨false,stationary false zeros,p⟩
  | succ k =>
    obtain ⟨a,b,eq,first,last⟩ := split_at_one p (needed (Nat.zero_lt_succ _))
    have inside := add_neutral first last (k+1)
    refine ⟨a,b,eq,?_⟩
    simpa only [List.append_assoc] using
      (chain_append ..).mpr ⟨false,stationary false zeros,inside⟩

#print axioms insert_all_neutrals
#print axioms fill
#print axioms add_neutral
end MalkisTickets
