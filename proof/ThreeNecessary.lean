import KernelReduction

/-! An endpoint in a five-thread registered program requires at least three
actors to move at least twice, even when all operations may be reordered. -/
namespace MalkisNecessary
open OMA.S_oeis_a290642 MalkisDiameter

def digit (p : Bool × Bool) := p.1.toNat+2*p.2.toNat

def allowed (i : Fin 5) (a b : Bool × Bool) : Bool :=
  let e := (digit a,digit b)
  if i=0 then [(1,3),(2,3),(3,1)].contains e else
  if i=1 then [(1,2),(3,0)].contains e else
  if i=2 then [(0,3),(2,1)].contains e else false

def P : Program 5 := fun i a b => allowed i a b=true
def st (k : Nat) : State 5 := (k.testBit 0,fun i => k.testBit (1+i.val))
def first (i : Fin 3) : Fin 5 := ⟨i.val,by omega⟩
def code (s : State 5) := s.1.toNat+2*(s.2 0).toNat+4*(s.2 1).toNat+8*(s.2 2).toNat
def tag (i : Fin 3) (s : State 5) :=
  (if i=0 then 4641 else if i=1 then 2561 else 1 : Nat).testBit (code s)
def put (s : State 5) (j : Fin 5) (d : Bool × Bool) : State 5 :=
  (d.1,Function.update s.2 j d.2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem local_check : ∀ (i : Fin 3) (s : State 5) (j : Fin 5) (d : Bool × Bool),
    tag i s=true → allowed j (s.1,s.2 j) d=true →
    (if j=first i then (put s j d).2 j=true else tag i (put s j d)=true) := by decide

theorem put_eq {i s t} (step : Acts P i s t) : put s i (t.1,t.2 i)=t := by
  refine Prod.ext rfl (funext (fun j => ?_))
  by_cases eq : j=i
  · subst j; simp [put]
  · simpa [put,eq] using step.2.1 j eq

theorem initial : ∀ i, tag i (st 0)=true := by decide
theorem final_excluded : ∀ i, tag i (st 1)=false ∧ (st 1).2 (first i)=false := by decide

theorem track {xs s} (run : Run P (st 0) xs s) (i : Fin 3) :
    (xs.count (first i)=0 → tag i s=true) ∧
    (xs.count (first i)=1 → s.2 (first i)=true) := by
  induction run with
  | start => exact ⟨fun _ => initial i,by simp⟩
  | @extend xs s t j prev step ih =>
    by_cases h : j=first i
    · subst j
      constructor
      · simp
      · intro count
        have prevZero : xs.count (first i)=0 := by simpa using count
        have update := local_check i s (first i) (t.1,t.2 (first i)) (ih.1 prevZero) step.1
        simpa [put] using update
    · have same : (j::xs).count (first i)=xs.count (first i) := by
        simp [List.count_cons,h]
      rw [same]
      constructor
      · intro eq
        have update := local_check i s j (t.1,t.2 j) (ih.1 eq) step.1
        simpa only [if_neg h,put_eq step] using update
      · intro eq
        exact (step.2.1 (first i) (Ne.symm h)).symm.trans (ih.2 eq)

theorem all_repeat {xs} (run : Run P (st 0) xs (st 1)) (i : Fin 3) : 2≤xs.count (first i) := by
  obtain ⟨a,b⟩ := track run i
  obtain ⟨zero,localZero⟩ := final_excluded i
  rw [zero] at a
  rw [localZero] at b
  by_contra! h
  rcases (show xs.count (first i)=0 ∨ xs.count (first i)=1 by omega) with k|k
  · exact Bool.noConfusion (a k)
  · exact Bool.noConfusion (b k)

theorem witness : Run P (st 0) [2,1,0,0,1,0,2] (st 1) := by
  have edge (i : Fin 5) (s t : Nat)
      (h : allowed i ((st s).1,(st s).2 i) ((st t).1,(st t).2 i)=true ∧
        (∀ j, j≠i → (st s).2 j=(st t).2 j) ∧ st s≠st t) : Acts P i (st s) (st t) := h
  exact (((((((Run.start.extend (edge 2 0 9 (by decide))).extend (edge 0 9 11 (by decide))).extend
    (edge 1 11 14 (by decide))).extend (edge 0 14 15 (by decide))).extend
    (edge 0 15 13 (by decide))).extend (edge 1 13 8 (by decide))).extend (edge 2 8 1 (by decide)))

theorem sharp_example : (∃ xs, Run P (st 0) xs (st 1)) ∧
    ∀ xs, Run P (st 0) xs (st 1) → ∀ i : Fin 3, 2≤xs.count (first i) :=
  ⟨⟨_,witness⟩,fun _ h i => all_repeat h i⟩

#print axioms sharp_example
end MalkisNecessary
