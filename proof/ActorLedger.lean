import LabelledBound
import CounterMeaning

namespace MalkisLedger
open MalkisReplay MalkisDecode MalkisProjection MalkisSlots MalkisLabelled MalkisTrace
open OMA.S_oeis_a290642

abbrev Native (n : Nat) := OMA.S_oeis_a290642.Program n
abbrev Full (n : Nat) := OMA.S_oeis_a290642.State n
def member {n} (f : Index n) (j : Fin n) := ∃ i, f i=j

/-- The unlisted non-controller threads must have private bit zero.
Listed tickets each account for one distinct private actor. -/
structure Book {n} (P : Native n) (t : Full n) (exempt : Fin n → Prop)
    (w : List (Event n)) : Prop where
  apart : ∀ e ∈ w, ¬ exempt e.actor
  once : (w.map Event.actor).Nodup
  valid : ∀ e ∈ w, P e.actor e.before e.after ∧ e.before.2=false ∧ e.after.2=t.2 e.actor ∧ e.before≠e.after
  covers : ∀ j, ¬ exempt j → t.2 j=true → j∈w.map Event.actor

theorem Book.permute {n P t B} {a b : List (Event n)} (h : Book P t B a) (p : a.Perm b) :
    Book P t B b :=
  ⟨fun e he => h.apart e (p.mem_iff.mpr he),(p.map _).nodup_iff.mp h.once,
    fun e he => h.valid e (p.mem_iff.mpr he),fun j hj b => (p.map _).mem_iff.mp (h.covers j hj b)⟩

theorem Book.change {n P t t' A B} {w : List (Event n)} (h : Book P t A w)
    (same : ∀ j, A j ↔ B j) (stable : ∀ j, ¬ A j → t.2 j=t'.2 j) :
    Book P t' B w := by
  refine ⟨fun e he hb => h.apart e he ((same _).mpr hb),h.once,?_,?_⟩
  · intro e he
    obtain ⟨r,b,c,ne⟩ := h.valid e he
    exact ⟨r,b,c.trans (stable _ (h.apart _ he)),ne⟩
  · intro j hj b
    have old : ¬ A j := fun ha => hj ((same j).mp ha)
    exact h.covers j old ((stable _ old).trans b)

theorem Book.drop {n P t A} {e : Event n} {w} (h : Book P t A (e::w)) :
    Book P t (fun j => A j ∨ j=e.actor) w := by
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h.once
  refine ⟨?_,nd,fun x hx => h.valid x (.tail _ hx),?_⟩
  · intro x hx
    rintro (a|eq)
    · exact h.apart x (.tail _ hx) a
    · exact fresh (List.mem_map.mpr ⟨x,hx,eq⟩)
  · intro j hj b
    have a := h.covers j (fun x => hj (.inl x)) b
    rcases List.mem_cons.mp a with eq|tail
    · exact (hj (.inr eq)).elim
    · exact tail

theorem Book.exemptUnused {n P t A} {w : List (Event n)} (h : Book P t A w) (j : Fin n)
    (absent : j∉w.map Event.actor) : Book P t (fun k => A k ∨ k=j) w := by
  refine ⟨?_,h.once,h.valid,fun k hk => h.covers k (fun ha => hk (.inl ha))⟩
  intro e he
  rintro (b|eq)
  · exact h.apart e he b
  · exact absent (List.mem_map.mpr ⟨e,he,eq⟩)

theorem Book.idle {n P t A} {w : List (Event n)} {j : Fin n}
    (h : Book P t (fun k => A k ∨ k=j) w) (idle : t.2 j=false) : Book P t A w := by
  refine ⟨fun e he ha => h.apart e he (.inl ha),h.once,h.valid,?_⟩
  intro k hk b
  apply h.covers k _ b
  rintro (a|rfl)
  · exact hk a
  · simp [idle] at b

theorem Book.insert {n P t A} {w : List (Event n)} {e : Event n}
    (h : Book P t (fun k => A k ∨ k=e.actor) w) (outside : ¬ A e.actor)
    (ok : P e.actor e.before e.after) (src : e.before.2=false) (dst : e.after.2=t.2 e.actor) :
    e.before≠e.after → Book P t A (e::w) := by
  intro eff
  refine ⟨?_,List.nodup_cons.mpr ⟨?_,h.once⟩,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact outside
    · exact fun ha => h.apart x old (.inl ha)
  · intro bad
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp bad
    exact h.apart x hx (.inr eq)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact ⟨ok,src,dst,eff⟩
    · exact h.valid x old
  · intro k hk b
    by_cases he : k=e.actor
    · exact List.mem_cons.mpr (.inl he)
    · exact .tail _ (h.covers k (fun alt => alt.elim hk he) b)

theorem privateAbsent {n} {j : Fin n} {w : List (Event n)} (absent : j∉w.map Event.actor) :
    privateWord j w=[] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have notEq : x.actor≠j := fun e => absent (List.mem_cons.mpr (.inl e.symm))
    have rest : j∉w.map Event.actor := fun h => absent (.tail _ h)
    simpa [privateWord,List.filterMap_cons,notEq] using ih rest

theorem Book.privateOk {n P t A} {w : List (Event n)} (h : Book P t A w) {j}
    (out : ¬ A j) : (privateWord j w).length ≤ 1 ∧ chain false (privateWord j w) (t.2 j) := by
  by_cases use : j∈w.map Event.actor
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp use
    obtain ⟨a,b,rfl⟩ := List.append_of_mem he
    have perm : (a++e::b).Perm (e::(a++b)) := List.perm_middle
    have front := h.permute perm
    have fresh := (List.nodup_cons.mp front.once).1
    have empty := privateAbsent fresh
    have eq : privateWord e.actor (e::(a++b))=[(e.before.2,e.after.2)] := by
      simpa [privateWord] using empty
    have reorder : privateWord e.actor (a++e::b)=[(e.before.2,e.after.2)] := by
      exact List.perm_singleton.mp (eq ▸ perm.filterMap _)
    rw [reorder]
    have good := front.valid e (.head _)
    exact ⟨Nat.le_refl 1,good.2.1.symm,good.2.2.1⟩
  · rw [privateAbsent use]
    have bit : t.2 j=false := Bool.eq_false_iff.mpr (fun eq => use (h.covers j out eq))
    exact ⟨by decide,bit.symm⟩

#print axioms Book.privateOk
end MalkisLedger
