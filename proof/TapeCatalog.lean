import ShortTapes

namespace MalkisCatalog
open MalkisTrace MalkisAnchor MalkisMeaning MalkisMasks MalkisTapes

def program (r : Nat) : Mask := Fin.ofNat (2^36) r
def target (r : Nat) : Small := Fin.ofNat 16 (r >>> 36)
def up (r : Nat) := (r >>> 40) % 16
def down (r : Nat) := (r >>> 44) % 16
def mark (r : Nat) := r.testBit 48
def tape (r : Nat) := r >>> 49
def width (k : Nat) := 49+4*k

def rowOK (k r : Nat) := decide (k ≤ limit (up r) (down r) (mark r)) &&
  accepts (program r) (target r) k 0 (tape r) (up r) (down r) (mark r)

def blockOK (k : Nat) : Nat → Nat → Bool
  | 0, data => data==0
  | n+1,data => rowOK k (data % (2^width k)) && blockOK k n (data >>> width k)

def row (k : Nat) : Nat → Nat → Nat
  | 0,data => data % (2^width k)
  | i+1,data => row k i (data >>> width k)

theorem checkedRow {k n data i} (checked : blockOK k n data=true) (hi : i < n) :
    rowOK k (row k i data)=true := by
  induction n generalizing data i with
  | zero => omega
  | succ n ih =>
    simp only [blockOK,Bool.and_eq_true] at checked
    cases i with
    | zero => exact checked.1
    | succ i => exact ih (data:=data >>> width k) (i:=i) checked.2 (by omega)

def certified (r : Nat) :=
  boundedSupport (rules (program r)) initial (cfg (target r)) (up r) (down r) (mark r)
    (limit (up r) (down r) (mark r))

theorem checkedPath {k n data i} (ok : blockOK k n data=true) (hi : i < n) :
    certified (row k i data) := by
  have h := checkedRow ok hi
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact witness h.2 h.1

structure Block where
  steps : Nat
  size : Nat
  data : Nat
  deriving Inhabited

def valid (b : Block) := blockOK b.steps b.size b.data
#print axioms checkedPath
end MalkisCatalog
