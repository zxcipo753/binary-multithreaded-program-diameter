import FoldThree

/-! Soundness of the counter compression, for an arbitrary relation of controller
steps on a shared bit and its vector of private bits. The remaining finite input
is exactly the closure of anchor supports under one external flip. -/
namespace MalkisMachine
open MalkisCounters

abbrev St (α : Type) := Bool × α

inductive Path {α : Type} (initial : α) (core : St α → St α → Prop) :
    Nat → Nat → St α → Bool → Nat → Prop where
  | start : Path initial core 0 0 (false,initial) false 0
  | inner {u d s t v k} : Path initial core u d s v k → core s t →
      Path initial core u d t (v || t.1) (k+1)
  | up {u d x v k} : Path initial core u d (false,x) v k →
      Path initial core (u+1) d (true,x) true (k+1)
  | down {u d x v k} : Path initial core u d (true,x) v k →
      Path initial core u (d+1) (false,x) true (k+1)

def Support {α} (z : α) (c : St α → St α → Prop) (u d : Nat) (s : St α) (want : Bool) :=
  ∃ seen k, Path z c u d s seen k ∧ (want=true → seen=true)

theorem visits {α z c u d} {s : St α} {v k} (p : Path z c u d s v k) :
    u+d>0 ∨ s.1=true → v=true := by
  induction p with
  | start => simp
  | @inner u d s t v k p e ih =>
    intro h
    rcases h with h|h
    · simp [ih (.inl h)]
    · simp [h]
  | up | down => simp

theorem visit_of_counts {α z c u d} {s : St α} {w}
    (p : Support z c u d s w) (nz : u+d>0) : Support z c u d s true := by
  obtain ⟨v,k,run,_⟩ := p
  exact ⟨v,k,run,fun _ => visits run (.inl nz)⟩

theorem forget {α z c u d} {s : St α} {w} (p : Support z c u d s w) :
    Support z c u d s false := by
  obtain ⟨v,k,run,_⟩ := p
  exact ⟨v,k,run,by simp⟩

theorem folded_pos {u d} (h : 0<u+d) : 0<(fold 5 u d).1+(fold 5 u d).2 := by
  simp only [fold,clip]
  split_ifs <;> omega

def Tag {α} (z : α) (c : St α → St α → Prop) (u d : Nat) (s : St α) (want : Bool) :=
  Support z c (fold 5 u d).1 (fold 5 u d).2 s want

def ArcClosure {α} (z : α) (c : St α → St α → Prop) (a b : Nat) : Prop :=
  ∀ x, (Tag z c a b (false,x) false → Tag z c (a+1) b (true,x) false) ∧
    (Tag z c a b (true,x) false → Tag z c a (b+1) (false,x) false)

theorem transport_closure {α z c a b u d} (h : QueriesAgree u d a b)
    (p : @ArcClosure α z c a b) : ArcClosure z c u d := by
  unfold ArcClosure Tag at *
  simpa only [h.1,h.2.1,h.2.2] using p

theorem unlimited {α z c}
    (finite : ∀ m≤3, ∀ h≤7, @ArcClosure α z c (m+h) m ∧ ArcClosure z c m (m+h)) :
    ∀ u d, ArcClosure z c u d := by
  intro u d
  obtain ⟨m,bm,h,bh,H|H⟩ := covers u d
  · exact transport_closure H (finite m bm h bh).1
  · exact transport_closure H (finite m bm h bh).2

theorem project {α z c u d} {s : St α} {v k}
    (finite : ∀ m≤3, ∀ h≤7, @ArcClosure α z c (m+h) m ∧ ArcClosure z c m (m+h))
    (p : Path z c u d s v k) : Tag z c u d s v := by
  induction p with
  | start => exact ⟨false,0,.start,by simp⟩
  | @inner u d s t v k p e ih =>
    obtain ⟨b,j,run,hb⟩ := ih
    refine ⟨b || t.1,j+1,.inner run e,?_⟩
    simp only [Bool.or_eq_true]
    exact Or.imp hb id
  | @up u d x v k p ih =>
    have H := ((unlimited finite u d) x).1 (forget ih)
    exact visit_of_counts H (folded_pos (by omega))
  | @down u d x v k p ih =>
    have H := ((unlimited finite u d) x).2 (forget ih)
    exact visit_of_counts H (folded_pos (by omega))

#print axioms project
end MalkisMachine
