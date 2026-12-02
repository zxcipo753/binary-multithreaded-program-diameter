import PoolReduction

/-! Each column of the packed lane table can be checked 32 programs at a time.
Multiplication copies a 32-bit column every 35 bits; selecting positions
0, 36, ..., 36·31 reads its bits diagonally through these copies. -/
namespace MalkisPlanes
open MalkisPackets MalkisData MalkisPool

def repeatBit (width : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^width * repeatBit width n

theorem copy_bit (u width n j b : Nat) (small : u<2^width) (row : j<n) (bit : b<width) :
    (u * repeatBit width n).testBit (width*j+b) = u.testBit b := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have e : u * repeatBit width (n+1) = 2^width * (u * repeatBit width n) + u := by
      simp only [repeatBit]; ring
    rw [e,Nat.testBit_two_pow_mul_add _ small]
    cases j with
    | zero => simp [bit]
    | succ j =>
      rw [Nat.mul_succ]
      have h : ¬ width*j+width+b < width := by omega
      rw [if_neg h,show width*j+width+b-width=width*j+b by omega]
      exact ih j (by omega)

def block (k a : Nat) := (baseVal k >>> (32*a)) % 2^32
def matchBlock (k a : Nat) :=
  let x := programs[a]?.getD 0
  let select := repeatBit 36 32
  (((x >>> k) &&& select) == ((block k a * repeatBit 35 32) &&& select))

theorem oneBlock {k a} (ok : matchBlock k a = true) (hk : k<36) (j : Nat) (hj : j<32) :
    (baseVal k).testBit (32*a+j) = (programAt (32*a+j)).testBit k := by
  have mask : (repeatBit 36 32).testBit (36*j)=true := by
    have e := copy_bit 1 36 32 j 0 (by decide) hj (by decide)
    simpa using e
  have small : block k a < 2^35 := lt_of_lt_of_le (Nat.mod_lt _ (by decide : 2^32>0)) (by decide)
  have left := copy_bit (block k a) 35 32 j j small hj (by omega)
  rw [show 35*j+j=36*j by omega] at left
  have h := congrArg (fun t : Nat => t.testBit (36*j)) (beq_iff_eq.mp ok)
  change ((programs[a]?.getD 0 >>> k) &&& repeatBit 36 32).testBit (36*j) =
    ((block k a * repeatBit 35 32) &&& repeatBit 36 32).testBit (36*j) at h
  simp only [Nat.testBit_and,mask,Bool.and_true] at h
  rw [left] at h
  have div : (32*a+j)/32=a := by omega
  have rem : (32*a+j)%32=j := by omega
  simp only [block,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hj,decide_true,Bool.true_and] at h
  simp only [programAt,unpack,div,rem,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,hk,decide_true,Bool.and_true]
  simpa only [Nat.add_comm k (36*j)] using h.symm

#print axioms oneBlock
end MalkisPlanes
