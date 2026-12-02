import LabelledDecode
import AnchorSemantics


namespace MalkisLabelled
open MalkisDecode MalkisReplay MalkisSlots MalkisTrace MalkisProjection MalkisAnchor
open OMA.S_oeis_a290642

def count {n} (w : List (Event n)) (a b : Bool) := (w.map kind).count (a,b)

theorem partition (xs : List BitStep) :
    xs.count (false,true)+xs.count (true,false)+xs.count (false,false)+
      xs.count (true,true)=xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨a,b⟩ := e
    cases a <;> cases b <;> simp [List.count_cons] <;> omega

theorem actorBudget {n} (f : Index n) (tickets : List (Event n)) (away : outside f tickets)
    (unique : (tickets.map Event.actor).Nodup) : 3+tickets.length ≤ n := by
  let core := (List.finRange 3).map f
  have distinct : core.Nodup := (List.nodup_finRange _).map f.injective
  have disj : core.Disjoint (tickets.map Event.actor) := by
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hb
    exact away e he i eq
  have h := (List.nodup_append.mpr ⟨distinct,unique,fun a ha b hb h => disj ha (h ▸ hb)⟩).length_le_card
  simpa [core] using h

/-- A description records one labelled outside operation per participating
outside thread, and an executable schedule of the three privileged threads. -/
structure Description {n} (P : OMA.S_oeis_a290642.Program n)
    (s t : OMA.S_oeis_a290642.State n) where
  core : Index n
  tickets : List (Event n)
  away : outside core tickets
  unique : (tickets.map Event.actor).Nodup
  enabled : permits P tickets
  ends : ∀ j, (∀ i, core i≠j) →
    (privateWord j tickets).length ≤ 1 ∧ chain (s.2 j) (privateWord j tickets) (t.2 j)
  trace : List Move
  runs : Exec (subprog core P) (projectState core s) trace (projectState core t)
  up : count tickets false true=ups trace
  down : count tickets true false=downs trace
  visit : 0 < count tickets true true → visited trace=true

abbrev SmallRuns (P : MalkisTrace.Program) (z : I → Bool) := ∀ t w v,
  Exec P (false,z) w t → (v=true → visited w=true) →
    boundedSupport P z t (ups w) (downs w) v (limit (ups w) (downs w) v)

/-- The finite three-controller length bound, combined with a normal
description, gives the platform's bound on the actual labelled program. -/
theorem bound {n} (five : 5 ≤ n) {P : OMA.S_oeis_a290642.Program n}
    {s t : OMA.S_oeis_a290642.State n} (start : s.1=false) (data : Description P s t)
    (small : SmallRuns (subprog data.core P) (projectState data.core s).2) :
    ∃ k ≤ 3*n, PathLength P k s t := by
  let z := count data.tickets false false
  let o := count data.tickets true true
  let v := decide (0 < o)
  have beginAt : projectState data.core s=(false,(projectState data.core s).2) := Prod.ext start rfl
  have canVisit : v=true → visited data.trace=true := fun h => data.visit (of_decide_eq_true h)
  obtain ⟨w,r,hu,hd,hv,len⟩ := small _ _ v (beginAt ▸ data.runs) canVisit
  have visit : 0 < o → visited w=true := fun h => hv (decide_eq_true h)
  have p := decode data.core start (beginAt.symm ▸ r) data.tickets data.away data.enabled data.ends
    (data.up.trans hu.symm) (data.down.trans hd.symm) visit
  refine ⟨w.length+z+o,?_,p⟩
  have total := partition (data.tickets.map kind)
  change count data.tickets false true+count data.tickets true false+z+o=_ at total
  rw [data.up,data.down,List.length_map] at total
  have budget := actorBudget _ _ data.away data.unique
  have cost := MalkisFinite.final_cost (v:=v) (u:=ups data.trace) (d:=downs data.trace)
    (neutral:=z+o) (by omega) five
  omega

#print axioms bound
end MalkisLabelled
