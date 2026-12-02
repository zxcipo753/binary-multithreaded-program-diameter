import CertificateData

/-! The 36 independent transition bits are evaluated in parallel on the
15,200 minimal programs, with a different valuation for each selected
controller replacement. The numeric parameters and program changes are
visible here; the packed transition families are inert certificate data. -/
namespace MalkisPackets
open MalkisData

def unpack (a : Array Nat) (width i : Nat) :=
  (a[i/32]?.getD 0 >>> (width*(i%32))) &&& (2^width-1)

def pool := 2^nPrograms-1

def atFuel (v : Nat → Nat) : Nat → Nat → Nat
  | 0, i => if i=1 then pool else 0
  | k+1, i =>
    if i<2 then (if i=1 then pool else 0) else
    let code := unpack nodes 36 (i-2)
    atFuel v k ((code >>> 6) &&& 16383) |||
      (v (code &&& 63) &&& atFuel v k ((code >>> 20) &&& 16383))

def run (v : Nat → Nat) (i : Nat) := atFuel v 36 i

def baseVal (i : Nat) := planes[i]?.getD 0

def root (u d s visit : Nat) := unpack rootIds 16 (2*(16*(10*u+d)+s)+visit)
def lookup (r : Nat → Nat) (u d s visit : Nat) :=
  let m := min 3 (min u d)
  let h := max (u-d) (d-u)
  let k := if h≤5 then h else 5+(h-5)%2
  let a := m + (if u>d then k else 0)
  let b := m + (if d>u then k else 0)
  r (root a b s visit)

def allN (n : Nat) (f : Nat → Bool) := (List.range n).all f

def closure : Bool :=
  let tab := run baseVal
  allN 4 fun m => allN 15 fun j => allN 16 fun s =>
    let u := m+(j-7)
    let d := m+(7-j)
    let a := lookup tab u d s 0
    let b := lookup tab (u+1-s%2) (d+s%2) (s^^^1) 0
    (a &&& b)==a

def edgeIndex (a b : Nat) := 3*a+b-(if a<b then 1 else 0)
def plusEvent (r : Nat → Nat) (u d s v a b : Nat) :=
  lookup r (u+(if a%2<b%2 then 1 else 0)) (d+(if a%2>b%2 then 1 else 0)) s
    (if a%2=1 ∧ b%2=1 then 1 else v)

def tableReplacing (eval : (Nat → Nat) → Nat → Nat) (i mask : Nat) : Nat → Nat :=
  eval (fun j => if j/12=i then (if mask.testBit (j%12) then pool else 0) else baseVal j)

def demoteAt (r : Nat → Nat) (alt : Nat → Nat → Nat) (a b c e m j priv v : Nat) : Bool := Id.run do
  let u := m+(j-7)
  let d := m+(7-j)
  let s := 2*priv+e%2
  let want := e/2
  let prem := plusEvent r u d (2*priv+c%2) v a b
  let mut ok := if want=0 then lookup r u d s v else 0
  if b/2=want then ok := ok ||| plusEvent r u d s v a b
  if c<2 then ok := ok ||| plusEvent r u d s v c e
  for i in [:3] do
    let bit := 2^(i+1)
    let old := (s/bit)%2
    let t := s-old*bit+want*bit
    let g := alt i
    if old=0 then ok := ok ||| lookup g u d t v
    for a' in [:2] do
      for lastBit in [:2] do
        let b' := 2*old+lastBit
        if a' != b' then
          ok := ok ||| (baseVal (12*i+edgeIndex a' b') &&& plusEvent g u d t v a' b')
  return (prem &&& ok)==prem

def caseCheck (eval : (Nat → Nat) → Nat → Nat) (a b c e : Nat) : Bool :=
  let r := eval baseVal
  let mask := (2^(edgeIndex a b)) ||| (2^(edgeIndex c e))
  let alt := tableReplacing eval
  let g0 := alt 0 mask
  let g1 := alt 1 mask
  let g2 := alt 2 mask
  let g := fun i => if i=0 then g0 else if i=1 then g1 else g2
  allN 4 fun m => allN 15 fun j => allN 8 fun priv =>
    allN (if m=0 ∧ j=7 then 2 else 1) fun v => demoteAt r g a b c e m j priv v

def allDemotions (eval : (Nat → Nat) → Nat → Nat) :=
  allN 2 fun a => allN 4 fun b => allN 2 fun shared => allN 4 fun e =>
    let c := 2*(b/2)+shared
    a==b || c==e || caseCheck eval a b c e

/-- An iterative evaluator with the same positive gates, intended for fast
independent execution on every lane at once. -/
def table (v : Nat → Nat) : Array Nat :=
  (List.range nNodes).foldl (fun (t : Array Nat) i =>
    let code := unpack nodes 36 i
    t.push (t[(code >>> 6) &&& 16383]?.getD 0 |||
      (v (code &&& 63) &&& t[(code >>> 20) &&& 16383]?.getD 0))) #[0,pool]

def allTables : Bool := Id.run do
  let raw := table baseVal
  let r := fun i => raw[i]?.getD 0
  for a in [:2] do
    for b in [:4] do
      for k in [:2] do
        let c := 2*(b/2)+k
        for e in [:4] do
          if a != b ∧ c != e then
            let mask := (2^(edgeIndex a b)) ||| (2^(edgeIndex c e))
            let make := fun i => table (fun j => if j/12=i then
              (if mask.testBit (j%12) then pool else 0) else baseVal j)
            let t0 := make 0
            let t1 := make 1
            let t2 := make 2
            let alt := fun i idx => (if i=0 then t0 else if i=1 then t1 else t2)[idx]?.getD 0
            for m in [:4] do
              for j in [:15] do
                for priv in [:8] do
                  for v in [:(if m=0 ∧ j=7 then 2 else 1)] do
                    if !demoteAt r alt a b c e m j priv v then return false
  return true

end MalkisPackets
