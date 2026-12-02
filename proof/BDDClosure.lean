import BDDData

/-! A finite entailment witness for the 960 worker transitions. Each witness
pair of diagram nodes splits on a variable, reducing to two smaller pairs.
The comparison is sound for any rule assignment; the numerical records
supply the child lookups. -/
namespace MalkisInclusion
open MalkisBDDData

def read (a : Array Nat) (width i : Nat) :=
  (a[i/64]?.getD 0 >>> (width*(i%64))) &&& (2^width-1)
def code (i : Nat) := read gates 44 (i-2)
def label (i : Nat) := if i<2 then 99 else code i &&& 63
def child (i v : Nat) (side : Bool) :=
  if i<2 ∨ label i ≠ v then i else (code i >>> (if side then 24 else 6)) &&& 262143
def pairKey (a b : Nat) := 32768*a+b
def row (i : Nat) := read checks 32 i

def locate (k : Nat) : Nat → Nat → Nat → Nat
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if lo≥hi then lo else
    let mid := (lo+hi)/2
    if row mid<k then locate k fuel (mid+1) hi else locate k fuel lo mid

def trivialPair (a b : Nat) := a==0 || b==1 || a==b
def cited (a b : Nat) : Bool :=
  let k := pairKey a b
  let i := locate k 15 0 count
  i<count && row i/32768==a && row i%32768==b

def witnessAt (i a b : Nat) := i<count && row i/32768==a && row i%32768==b
def edgeTest (i parent a b : Nat) := trivialPair a b ||
  (decide (pairKey a b<parent) && witnessAt i a b)
def link (i : Nat) (s : Bool) := (read links 28 i >>> (if s then 14 else 0)) &&& 16383

def rowTest (i : Nat) : Bool :=
  let a := row i/32768
  let b := row i%32768
  let v := min (label a) (label b)
  (a<size+2 && b<size+2) &&
    edgeTest (link i false) (pairKey a b) (child a v false) (child b v false) &&
    edgeTest (link i true) (pairKey a b) (child a v true) (child b v true)

def Model (p value : Nat → Bool) : Prop :=
  (value 0 = false) ∧ (value 1 = true) ∧ ∀ (i : Nat), (2 ≤ i) → (i < size + 2) →
    value i = value ((code i >>> (if p (label i) then 24 else 6)) &&& 262143)

theorem select_child {p value} (M : Model p value) {i} (lim : i<size+2) (v : Nat) :
    value i = value (child i v (p v)) := by
  by_cases h : i<2 ∨ label i≠v
  · simp only [child,if_pos h]
  · have hi : 2 ≤ i := by omega
    have hv : label i=v := by by_contra ne; exact h (.inr ne)
    rw [child,if_neg h,←hv]
    exact M.2.2 i hi lim

theorem cited_mem {a b} (h : cited a b=true) :
    ∃ i<count, row i/32768=a ∧ row i%32768=b := by
  simp only [cited,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨_,h.1.1,h.1.2,h.2⟩

theorem trivial_sound {p value a b} (M : Model p value) (h : trivialPair a b=true) :
    value a=true → value b=true := by
  simp only [trivialPair,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl
  · simp [M.1]
  · exact fun _ => M.2.1
  · exact id

theorem rows_sound {p value} (M : Model p value) (rows : ∀ i<count, rowTest i=true) :
    ∀ a b, cited a b=true → value a=true → value b=true := by
  have go (k) : ∀ a b, pairKey a b=k → (∃ i<count, row i/32768=a ∧ row i%32768=b) → value a=true → value b=true := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b eq known ha
      obtain ⟨i,hi,ea,eb⟩ := known
      have good := rows i hi
      simp only [rowTest,ea,eb,Bool.and_eq_true,decide_eq_true_eq] at good
      let v := min (label a) (label b)
      have step (c : Bool) (test : edgeTest (link i c) (pairKey a b) (child a v c) (child b v c)=true) :
          value (child a v c)=true → value (child b v c)=true := by
        simp only [edgeTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
        rcases test with t|⟨lt,ref⟩
        · exact trivial_sound M t
        · simp only [witnessAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ref
          exact ih _ (lt.trans_eq eq) _ _ rfl ⟨_,ref.1.1,ref.1.2,ref.2⟩
      have chosen : edgeTest (link i (p v)) (pairKey a b) (child a v (p v)) (child b v (p v))=true := by
        cases p v
        · exact good.1.2
        · exact good.2
      exact (select_child M good.1.1.2 v).trans
        (step _ chosen ((select_child M good.1.1.1 v).symm.trans ha))
  exact fun a b x => go (pairKey a b) a b rfl (cited_mem x)

def anchor (u d s : Nat) :=
  let m := min 3 (min u d)
  let h := max (u-d) (d-u)
  let k := if h≤5 then h else 5+(h-5)%2
  let a := m + (if u>d then k else 0)
  let b := m + (if d>u then k else 0)
  read roots 20 (2*(16*(10*a+b)+s))

def obligations (m j s : Nat) :=
  let u := m+(j-7)
  let d := m+(7-j)
  let a := anchor u d s
  let b := anchor (u+1-s%2) (d+s%2) (s^^^1)
  trivialPair a b || cited a b

#print axioms rows_sound
end MalkisInclusion
