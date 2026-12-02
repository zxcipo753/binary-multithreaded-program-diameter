import RegisteredReduction
import CertifiedWorkerEdges
import RuleEncoding

/-! Interpretation of the checked binary decision diagram in the registry
model. Shared state occupies bit zero; private states use bits one to three. -/
namespace MalkisGrid
open MalkisTrace MalkisAnchor MalkisFinite MalkisMeaning MalkisReplace
open MalkisCounters MalkisInclusion MalkisBDDData MalkisEncoding
def localIndex (x : I → Bool) := (x 0).toNat+2*(x 1).toNat+4*(x 2).toNat
def stateIndex (s : Config) := 2*localIndex s.2+s.1.toNat
def index (u d s v : Nat) := read roots 20 (2*(16*(10*u+d)+s)+v)
def grid : Answer := fun P p s v => eval (mask P).testBit (index p.1 p.2 (stateIndex s) v.toNat)=true

theorem anchor_index (u d s : Nat) :
    anchor u d s=index (fold 5 u d).1 (fold 5 u d).2 s 0 := by
  unfold anchor index fold
  congr 3
  have order : min 3 (min u d)=min (min u d) 3 := Nat.min_comm ..
  rw [order]
  by_cases h : u ≤ d
  · have z := Nat.sub_eq_zero_of_le h
    rw [z,Nat.zero_max]
    by_cases eq : u=d
    · subst d; simp [clip]
    · have less : u < d := by omega
      simp [clip,less,Nat.not_lt_of_ge h]
  · have z := Nat.sub_eq_zero_of_le (by omega : d ≤ u)
    have less : d < u := by omega
    rw [z,Nat.max_zero]
    simp [clip,less,Nat.not_lt_of_ge (Nat.le_of_lt less)]

private theorem local_size (x : I → Bool) : localIndex x < 8 := by
  unfold localIndex
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

private theorem toggle (a : Fin 8) :
    (2*a.val)^^^1=2*a.val+1 ∧ (2*a.val+1)^^^1=2*a.val := by fin_cases a <;> decide

theorem number_step (P : MalkisTrace.Program) {m j : Nat} (hm : m < 4) (hj : j < 15) :
    folded_step (fun u d => grid P (u,d)) (m+(j-7)) (m+(7-j)) := by
  intro x
  let k := localIndex x
  have hk : k < 8 := local_size x
  have toggles := toggle ⟨k,hk⟩
  let u := m+(j-7)
  let d := m+(7-j)
  have odd : (2*k+1)%2=1 := by omega
  have even : 2*k%2=0 := by omega
  constructor
  · have step := certifiedWorkerEdges (mask P).testBit m j (2*k) hm hj (by omega)
    simp only [even,Nat.sub_zero,Nat.add_zero,toggles.1,anchor_index] at step
    simpa only [copies,grid,stateIndex,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] using step
  · have step := certifiedWorkerEdges (mask P).testBit m j (2*k+1) hm hj (by omega)
    simp only [odd,Nat.add_sub_cancel,toggles.2,anchor_index] at step
    simpa only [copies,grid,stateIndex,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] using step

/-- This field of the finite reduction is discharged by the actual data. -/
theorem all_workers (P : MalkisTrace.Program) (m : Nat) (hm : m ≤ 3) (h : Nat) (hh : h ≤ 7) :
    folded_step (fun u d => grid P (u,d)) (m+h) m ∧ folded_step (fun u d => grid P (u,d)) m (m+h) := by
  have a := number_step P (m:=m) (j:=7+h) (by omega) (by omega)
  have b := number_step P (m:=m) (j:=7-h) (by omega) (by omega)
  simpa [show 7-(7-h)=h by omega,show 7-h-7=0 by omega,show 7-(7+h)=0 by omega] using And.intro a b

#print axioms all_workers
end MalkisGrid
