import ProgramPoolBound
import StaticGate

/-! A certificate records both indexed roots and the permitted extra rule.
The proof checks the fifteen-thousand-bit inclusion against those same roots. -/
namespace MalkisBook
open MalkisLaneImp MalkisPackets MalkisCircuit MalkisPoolBound
open MalkisTrace MalkisFlux MalkisAnchor MalkisCounters

structure EdgeFact where
  a : Nat
  b : Nat
  k : Option Nat
  valid : implication a b k

def checked {a b} (k : Option Nat) (l : Gate a) (r : Gate b)
    (test : (l.value baseVal &&& r.value (forcePlanes k)) = l.value baseVal) : EdgeFact :=
  ⟨a,b,k,by unfold implication; rwa [← l.correct,← r.correct]⟩

def number (a b : Nat) (k : Option Nat) := (a*16384+b)*37+k.getD 36
abbrev Book := Nat → EdgeFact

def accepts (f : Book) (a b : Nat) (k : Option Nat) : Bool :=
  (a==b && k==none) || (let e := f (number a b k); a==e.a && b==e.b && k==e.k)

theorem sound (book : Book) {a b k} (h : accepts book a b k=true) : implication a b k := by
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨⟨ha,hb⟩,hk⟩
  · unfold implication
    have same : forcePlanes none=baseVal := by funext i; simp [forcePlanes]
    rw [same,Nat.and_self]
  · have resolve (e : EdgeFact) (a b : Nat) (k : Option Nat) (x : a=e.a) (y : b=e.b) (z : k=e.k) : implication a b k := by
      rw [x,y,z]; exact e.valid
    exact resolve _ _ _ _ ha hb hk

abbrev Has (book : Book) (u d : Nat) (s : Config) (v : Bool)
    (a b : Nat) (t : Config) (w : Bool) :=
  accepts book (cellRoot u d s v) (cellRoot a b t w) none=true

abbrev WorkerTest (book : Book) (u d : Nat) := ∀ l : I → Bool,
  Has book (fold 5 u d).1 (fold 5 u d).2 (false,l) false
    (fold 5 (u+1) d).1 (fold 5 (u+1) d).2 (true,l) false ∧
  Has book (fold 5 u d).1 (fold 5 u d).2 (true,l) false
    (fold 5 u (d+1)).1 (fold 5 u (d+1)).2 (false,l) false

theorem worker {book u d} (h : WorkerTest book u d) : FoldedEdges u d :=
  fun l => ⟨sound book (h l).1,sound book (h l).2⟩

abbrev OrdinaryTest (f : Book) (u d : Nat) :=
  (∀ (s : Config) (i : I) (t : State) (v : Bool),
    accepts f (cellRoot u d s v) (cellRoot u d (place s i t) (v || t.1)) (permBit i (entry s i,t))=true) ∧
  (u<9 → ∀ l v, Has f u d (false,l) v (u+1) d (true,l) true) ∧
  (d<9 → ∀ l v, Has f u d (true,l) v u (d+1) (false,l) true) ∧
  (∀ s, Has f u d s true u d s false)

theorem ordinary (book : Book) (h : ∀ u≤9, ∀ d≤9, OrdinaryTest book u d) : Ordinary where
  core u hu d hd s i t v := sound _ ((h u hu d hd).1 s i t v)
  up u hu d hd l v := sound _ ((h u (by omega) d hd).2.1 hu l v)
  down u hu d hd l v := sound _ ((h u hu d (by omega)).2.2.1 hd l v)
  forget u hu d hd s := sound _ ((h u hu d hd).2.2.2 s)

end MalkisBook
