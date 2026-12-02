import OMAStatements.S_oeis_a290642

namespace MalkisZero
open OMA.S_oeis_a290642

def zero (n : Nat) : State n := (false,fun _ => false)
def change {n} (a s : State n) : State n := (xor a.1 s.1,fun i => xor (a.2 i) (s.2 i))
def localChange {n} (a : State n) (i : Fin n) (p : Bool × Bool) :=
  (xor a.1 p.1,xor (a.2 i) p.2)
def conjugate {n} (P : Program n) (a : State n) : Program n :=
  fun i s t => P i (localChange a i s) (localChange a i t)

@[simp] theorem back {a b : Bool} : xor a (xor a b)=b := by cases a <;> cases b <;> rfl
@[simp] theorem local_back {n} (a : State n) (i x) : localChange a i (localChange a i x)=x := by
  simp [localChange]
@[simp] theorem twice {n} (a s : State n) : change a (change a s)=s := by simp [change]
@[simp] theorem start {n} (a : State n) : change a a=zero n := by simp [change,zero]
@[simp] theorem conjugate_back {n} (P : Program n) a : conjugate (conjugate P a) a=P := by
  funext i s t; simp [conjugate]

theorem one {n} {P : Program n} {s t} (p : Step P s t) (a : State n) :
    Step (conjugate P a) (change a s) (change a t) := by
  obtain ⟨i,edge,rest⟩ := p
  refine ⟨i,by simpa [conjugate,localChange,change] using edge,?_⟩
  intro j ne
  simp [change,rest j ne]

theorem forward {n} {P : Program n} {s t k} (p : PathLength P k s t) (a : State n) :
    PathLength (conjugate P a) k (change a s) (change a t) := by
  induction k generalizing s with
  | zero => exact congrArg (change a) p
  | succ k ih =>
    obtain ⟨u,edge,tail⟩ := p
    exact ⟨_,one edge a,ih tail⟩

theorem exact_length {n} (P : Program n) (s t : State n) (k) :
    PathLength P k s t ↔ PathLength (conjugate P s) k (zero n) (change s t) := by
  constructor
  · intro p; simpa using forward p s
  · intro p
    have q : PathLength (conjugate P s) k (change s s) (change s t) := by simpa using p
    simpa only [conjugate_back,twice] using forward q s

#print axioms exact_length
end MalkisZero
