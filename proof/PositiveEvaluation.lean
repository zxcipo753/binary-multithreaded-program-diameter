import FlatPoolMeaning
import CertifiedPlanes

/-! The iterative program stores the two children before their parent.
The strict increase in variable index bounds every read by the 36 levels
used by the logical interpretation. -/
namespace MalkisPositiveEval
open MalkisPackets MalkisData

def low (word : Nat) := (word >>> 6) &&& 16383
def high (word : Nat) := (word >>> 20) &&& 16383
def bit (word : Nat) := word &&& 63
def node (r : Nat) := unpack nodes 36 (r-2)
def level (r : Nat) := if r<2 then 36 else bit (node r)

def validAt (i : Nat) :=
  let c := node (i+2)
  decide (bit c < 36 ∧ low c < i+2 ∧ high c < i+2 ∧
    bit c < level (low c) ∧ bit c < level (high c))

def initialTable (v : Nat → Nat) (n : Nat) : Array Nat :=
  (List.range n).foldl (fun (t : Array Nat) i =>
    let c := unpack nodes 36 i
    t.push (t[low c]?.getD 0 ||| (v (bit c) &&& t[high c]?.getD 0))) #[0,pool]

theorem succ (v) (n : Nat) :
    initialTable v (n+1) = (initialTable v n).push (
      (initialTable v n)[low (node (n+2))]?.getD 0 |||
        (v (bit (node (n+2))) &&& (initialTable v n)[high (node (n+2))]?.getD 0)) := by
  simp [initialTable,List.range_succ,node]

theorem length (v n) : (initialTable v n).size=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ,Array.size_push,ih]

def val (v : Nat → Nat) (n i : Nat) := (initialTable v n)[i]?.getD 0

theorem old (v) {n i : Nat} (hi : i<n+2) : val v (n+1) i=val v n i := by
  have bound : i<(initialTable v n).size := (length v n).symm ▸ hi
  simp only [val,succ,Array.getElem?_push,if_neg (Nat.ne_of_lt bound)]

theorem newNode (v) (n : Nat) : val v (n+1) (n+2) =
    val v n (low (node (n+2))) ||| (v (bit (node (n+2))) &&& val v n (high (node (n+2)))) := by
  simp only [val,succ,Array.getElem?_push,length,ite_true,Option.getD_some]

theorem terminal {v n r k} (small : r<2) : val v n r = atFuel v k r := by
  induction n with
  | zero =>
    have h : r=0 ∨ r=1 := by omega
    rcases h with rfl|rfl <;> cases k <;> rfl
  | succ n ih => rw [old v (by omega),ih]

theorem correct (ok : ∀ i<nNodes, validAt i=true) (v) {n : Nat} (hn : n≤nNodes) :
    ∀ r<n+2, ∀ k, 36≤k+level r → val v n r=atFuel v k r := by
  induction n with
  | zero => intro r hr k _; exact terminal hr
  | succ n ih =>
    intro r hr k depth
    by_cases h : r<n+2
    · rw [old v h]; exact ih (by omega) r h k depth
    · have eq : r=n+2 := by omega
      subst r
      have good : bit (node (n+2)) < 36 ∧ low (node (n+2)) < n+2 ∧ high (node (n+2)) < n+2 ∧
          bit (node (n+2)) < level (low (node (n+2))) ∧ bit (node (n+2)) < level (high (node (n+2))) :=
        of_decide_eq_true (ok n (by omega))
      simp only [level,show ¬n+2<2 by omega,if_false] at depth
      obtain ⟨levelBound,lo,hi,ordL,ordH⟩ := good
      cases k with
      | zero => omega
      | succ k =>
        rw [newNode,ih (by omega) _ lo k (by omega),ih (by omega) _ hi k (by omega)]
        simp [atFuel,low,high,bit,node]

theorem table_eq_run (ok : ∀ i<nNodes, validAt i=true) (v) {r : Nat} (hr : r<nNodes+2) :
    (table v)[r]?.getD 0 = run v r :=
  correct ok v (Nat.le_refl nNodes) r hr 36 (by omega)

#print axioms table_eq_run
end MalkisPositiveEval
