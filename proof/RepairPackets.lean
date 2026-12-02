import ExchangePlanes
import ProgramPoolBound

/-! Each bit of a packet is a separate program. The logical connectives below
interpret the replacement test, including the existential controller and the
source controller's actual permitted transitions. -/
namespace MalkisRepairPackets
open MalkisData MalkisPackets MalkisTrace MalkisFlux MalkisGrid MalkisEncoding
open MalkisReplace MalkisPoolReduction MalkisPositiveGrid MalkisLaneImp

structure Packet (A : Nat → Prop) where
  bits : Nat
  exactAt : ∀ j < nPrograms, bits.testBit j=true ↔ A j

def castP {A B} (p : Packet A) (h : ∀ j, A j ↔ B j) : Packet B :=
  ⟨p.bits,fun j lim => (p.exactAt j lim).trans (h j)⟩

def pureP (A : Prop) [Decidable A] : Packet (fun _ => A) where
  bits := if A then pool else 0
  exactAt j hj := by by_cases a : A <;> simp [a,activeLane j hj]

def orP {A B} (p : Packet A) (q : Packet B) : Packet (fun j => A j ∨ B j) where
  bits := p.bits ||| q.bits
  exactAt j hj := by simp only [Nat.testBit_or,Bool.or_eq_true,p.exactAt j hj,q.exactAt j hj]

def andP {A B} (p : Packet A) (q : Packet B) : Packet (fun j => A j ∧ B j) where
  bits := if p.bits=0 then 0 else p.bits &&& q.bits
  exactAt j hj := by
    by_cases h : p.bits=0
    · have no : ¬A j := by intro y; have bit := (p.exactAt j hj).mpr y; simp [h] at bit
      simp [h,no]
    · simp only [h,if_false,Nat.testBit_and,Bool.and_eq_true,p.exactAt j hj,q.exactAt j hj]

def overList {α : Type} {F : α → Nat → Prop} (f : ∀ a, Packet (F a)) :
    (xs : List α) → Packet (fun j => ∃ a∈xs, F a j)
  | [] => castP (pureP False) (by simp)
  | x::xs => castP (orP (f x) (overList f xs)) (by simp)

class Domain (α : Type) where
  entries : List α
  complete : ∀ a, a∈entries

instance : Domain Bool := ⟨[false,true],by decide⟩
instance (n : Nat) : Domain (Fin n) := ⟨List.finRange n, fun _ => List.mem_finRange _⟩
instance {α β} [a : Domain α] [b : Domain β] : Domain (α × β) where
  entries := a.entries.flatMap (fun x => b.entries.map (fun y => (x,y)))
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,a.complete _,List.mem_map.mpr ⟨y,b.complete _,rfl⟩⟩

def existsP {α : Type} [d : Domain α] {F : α → Nat → Prop} (f : ∀ a, Packet (F a)) :
    Packet (fun j => ∃ a, F a j) :=
  castP (overList f d.entries) (by intro j; simp [d.complete])

abbrev Prog := Nat → MalkisTrace.Program
abbrev At (P : Prog) := ∀ (u d : Nat) (s : Config) (v : Bool),
  Packet (fun j => positive (P j) (u,d) s v)
abbrev Get := (Nat → Nat) → Nat → Nat
abbrev Accurate (get : Get) := ∀ v r, get v r=run v r

def baseProgram : Prog := fun j => MalkisMasks.rules (atMask j)
def swapped (i : I) (e f : Edge) : Prog := fun j => Function.update (baseProgram j) i (two e f)

def baseAt (get : Get) (h : Accurate get) : At baseProgram := fun u d s v =>
  ⟨get baseVal (cellRoot u d s v),fun j hj => by
    rw [h,MalkisPlanes.base_lane j hj]
    unfold positive baseProgram
    rw [mask_rules]; rfl⟩

def swapAt (get : Get) (h : Accurate get) (i : I) (e f : Edge) (he : e.1≠e.2)
    (hf : f.1≠f.2) : At (swapped i e f) := fun u d s v =>
  ⟨tableReplacing get i.val (MalkisExchangePlanes.pairBits e f) (cellRoot u d s v), by
    intro j hj
    let r := cellRoot u d s v
    change (tableReplacing get i.val (MalkisExchangePlanes.pairBits e f) r).testBit j=true ↔
      MalkisLanes.satisfies (mask (Function.update (baseProgram j) i (two e f))) (family 36 r)=true
    have eq : tableReplacing get i.val (MalkisExchangePlanes.pairBits e f) r =
      tableReplacing run i.val (MalkisExchangePlanes.pairBits e f) r := h _ _
    rw [eq,MalkisExchangePlanes.exchanged_lane hj i he hf]
    rfl⟩

def plainP {P : Prog} (hit : At P) (s : Config) (v : Bool) (u d : Nat) :
    Packet (fun j => plain positive (P j) s v u d) :=
  let xy := MalkisCounters.fold 5 u d
  hit xy.1 xy.2 s (if xy=(0,0) then v else false)

def addP {P : Prog} (hit : At P) (s : Config) (v : Bool) (u d : Nat) (e : Edge) :
    Packet (fun j => add positive (P j) s v u d e) := by
  rcases e with ⟨⟨a,c⟩,b,t⟩
  cases a <;> cases b
  · exact plainP hit s v u d
  · exact plainP hit s v (u+1) d
  · exact plainP hit s v u (d+1)
  · exact plainP hit s true u d

def demoteP {P : Prog} (hit : At P) (s : Config) (v : Bool) (u d : Nat)
    {R : Nat → Edge → Prop} (allowed : ∀ x, Packet (fun j => R j x)) (out : Bool) :
    Packet (fun j => demoted positive (P j) s v u d (R j) out) :=
  orP (andP (pureP (out=false)) (plainP hit s v u d))
    (existsP (fun e : Edge => andP (allowed e) (andP (pureP (e.1≠e.2))
      (andP (pureP (e.1.2=false)) (andP (pureP (e.2.2=out)) (addP hit s v u d e))))))

def originalRule (i : I) (e : Edge) : Packet (fun j => baseProgram j i e) :=
  if h : e.1=e.2 then castP (pureP False) (by simp [baseProgram,MalkisMasks.rules,h])
  else ⟨baseVal (idx i e),fun j hj => by rw [MalkisPlanes.column _ j hj]; simp [baseProgram,MalkisMasks.rules,h,atMask]⟩

def conclusionP (get : Get) (h : Accurate get) (u d : Nat) (v : Bool) (l : I → Bool)
    (e f : Edge) (he : e.1≠e.2) (hf : f.1≠f.2) :=
  orP (demoteP (baseAt get h) (f.2.1,l) v u d (R:=fun _ => two e f)
      (fun x => @pureP (two e f x) (inferInstanceAs (Decidable (x=e ∨ x=f)))) f.2.2)
    (existsP (fun i : I => demoteP (swapAt get h i e f he hf)
      (f.2.1,Function.update l i f.2.2) v u d (originalRule i) (l i)))

abbrev Source (get : Get) (h : Accurate get) (u d : Nat) (v : Bool) (l : I → Bool) (e f : Edge) :=
  addP (baseAt get h) (f.1.1,l) v u d e

theorem from_inclusion (get : Get) (h : Accurate get) (u d : Nat) (v : Bool) (l : I → Bool)
    (e f : Edge) (he : e.1≠e.2) (hf : f.1≠f.2)
    (test : (Source get h u d v l e f).bits &&& (conclusionP get h u d v l e f he hf).bits =
      (Source get h u d v l e f).bits) (j : Nat) (hj : j<nPrograms) :
    obligation positive (baseProgram j) u d v l e f := by
  intro src
  have bit := ((Source get h u d v l e f).exactAt j hj).mpr src
  have ok := congrArg (fun n : Nat => n.testBit j) test
  simp only [Nat.testBit_and,bit,Bool.true_and] at ok
  exact ((conclusionP get h u d v l e f he hf).exactAt j hj).mp ok

#print axioms from_inclusion
end MalkisRepairPackets
