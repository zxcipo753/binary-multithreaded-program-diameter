import OMAStatements.S_oeis_a290642

namespace MalkisClock
open OMA.S_oeis_a290642

def digit (p : Bool × Bool) := 2*p.1.toNat+p.2.toNat

def prog {n} (c : Fin n) : Program n := fun i p q =>
  if i=c then digit q=digit p+1 else p=(true,false) ∧ q=(false,true)

def doneSet {n} (c : Fin n) (s : State n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j≠c ∧ s.2 j=true)

def score {n} (c : Fin n) (s : State n) :=
  3*(doneSet c s).card + digit (s.1,s.2 c)

theorem step_gain {n} {c : Fin n} {s t} (a : Step (prog c) s t) :
    score c t = score c s + 1 := by
  obtain ⟨i,move,unchanged⟩ := a
  by_cases eq : i=c
  · subst i
    have same : doneSet c s = doneSet c t := by
      ext j
      by_cases hj : j=c
      · simp [doneSet,hj]
      · simp [doneSet,hj,unchanged j hj]
    have gain : digit (t.1,t.2 c) = digit (s.1,s.2 c)+1 := by simpa [prog] using move
    simp only [score,←same,gain,Nat.add_assoc]
  · obtain ⟨before,after⟩ : (s.1,s.2 i)=(true,false) ∧ (t.1,t.2 i)=(false,true) := by
      simpa [prog,eq] using move
    have gs := congrArg Prod.fst before
    have gt := congrArg Prod.fst after
    have bs := congrArg Prod.snd before
    have bt := congrArg Prod.snd after
    simp only at gs gt bs bt
    have change : doneSet c t = insert i (doneSet c s) := by
      ext j
      by_cases h : j=i
      · subst j; simp [doneSet,eq,bt]
      · simp [doneSet,h,unchanged j h]
    have fresh : i ∉ doneSet c s := by simp [doneSet,bs]
    have cc := unchanged c (Ne.symm eq)
    simp only [score,change,Finset.card_insert_of_notMem fresh,digit,gs,gt,←cc]
    simp; omega

theorem path_gain {n} {c : Fin n} {s t k} (p : PathLength (prog c) k s t) :
    score c t = score c s + k := by
  induction k generalizing s with
  | zero => change s=t at p; simp [p]
  | succ k ih =>
    obtain ⟨u,h,rest⟩ := p
    have := step_gain h
    have := ih rest
    omega

def st {n} (c : Fin n) (A : Finset (Fin n)) (g l : Bool) : State n :=
  (g, fun j => if j=c then l else decide (j∈A))

theorem tick {n} {c : Fin n} {A : Finset (Fin n)} {g l g' l'}
    (h : digit (g',l')=digit (g,l)+1) :
    Step (prog c) (st c A g l) (st c A g' l') := by
  exact ⟨c,by simpa [prog,st] using h,by intro j hj; simp [st,hj]⟩

theorem useWorker {n} {c i : Fin n} (hc : i≠c) {A : Finset (Fin n)} (hn : i∉A) :
    Step (prog c) (st c A true false) (st c (insert i A) false false) := by
  refine ⟨i,by simp [prog,st,hc,hn],?_⟩
  intro j hj
  by_cases h : j=c <;> simp [st,h,hj]

theorem concat {n} {P : Program n} {s t u a b}
    (p : PathLength P a s t) (q : PathLength P b t u) : PathLength P (a+b) s u := by
  induction a generalizing s with
  | zero => change s=t at p; simpa [p] using q
  | succ a ih =>
    obtain ⟨v,edge,tail⟩ := p
    rw [Nat.succ_add]
    exact ⟨v,edge,ih tail⟩

theorem fill {n} (c : Fin n) (A : Finset (Fin n)) (hn : c∉A) :
    PathLength (prog c) (3*A.card) (st c ∅ false false) (st c A false false) := by
  induction A using Finset.induction_on with
  | empty => simp [PathLength]
  | @insert i A fresh ih =>
    have hi : c ≠ i := fun eq => hn (eq ▸ Finset.mem_insert_self _ _)
    have hA : c ∉ A := fun h => hn (Finset.mem_insert_of_mem h)
    have three : PathLength (prog c) 3 (st c A false false) (st c (insert i A) false false) :=
      ⟨_,tick (g':=false) (l':=true) rfl,_,tick (g':=true) (l':=false) rfl,
        _,useWorker (Ne.symm hi) fresh,rfl⟩
    simpa [Finset.card_insert_of_notMem fresh,Nat.mul_add] using concat (ih hA) three

theorem attainment {n : Nat} (hn : 0<n) : 3*n ∈ AttainableLengths n := by
  let c : Fin n := ⟨0,hn⟩
  let A := (Finset.univ : Finset (Fin n)).erase c
  let s := st c ∅ false false
  let t := st c A true true
  have hnA : c∉A := Finset.notMem_erase _ _
  have hA : A.card+1=n := by
    simp [A,Finset.card_erase_of_mem]; omega
  have last : PathLength (prog c) 3 (st c A false false) t :=
    ⟨_,tick (g':=false) (l':=true) rfl,_,tick (g':=true) (l':=false) rfl,
      _,tick (g':=true) (l':=true) rfl,rfl⟩
  have reach := concat (fill c A hnA) last
  have hlen : 3*A.card+3=3*n := by omega
  rw [hlen] at reach
  refine ⟨prog c,s,t,reach,?_⟩
  intro k h
  have h₁ : score c t = score c s + 3*n := path_gain reach
  have h₂ : score c t = score c s + k := path_gain h
  exact Nat.le_of_eq (Nat.add_left_cancel (h₁.symm.trans h₂))

#print axioms attainment
end MalkisClock
