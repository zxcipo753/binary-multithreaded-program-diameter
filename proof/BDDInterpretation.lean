import BDDClosure

namespace MalkisInclusion
open MalkisBDDData

def desc (i : Nat) (b : Bool) := (code i >>> (if b then 24 else 6)) &&& 262143

def eval (p : Nat → Bool) (i : Nat) : Bool :=
  if i<2 then decide (i=1) else
  let j := desc i (p (label i))
  if _h : j < i then eval p j else false
termination_by i

def valid (i : Nat) : Bool := desc (i+2) false < i+2 && desc (i+2) true < i+2

theorem evalModel (refs : ∀ i<size, valid i=true) (p : Nat → Bool) : Model p (eval p) := by
  refine ⟨by rw [eval]; rfl,by rw [eval]; rfl,?_⟩
  intro i hi lim
  have eq : i-2+2=i := by omega
  have pair := refs (i-2) (by omega)
  simp only [valid,eq,Bool.and_eq_true,decide_eq_true_eq] at pair
  have smaller : desc i (p (label i)) < i := by cases p (label i) <;> first | exact pair.1 | exact pair.2
  conv_lhs => rw [eval]
  simp only [if_neg (show ¬i<2 by omega),dif_pos smaller]
  rfl

#print axioms evalModel
end MalkisInclusion
