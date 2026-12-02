import Mathlib.Tactic

/-! Why two additional same-direction workers cost at most six steps.
The flux of a controller move is +1 for a shared down flip, -1 for an up
flip, and zero otherwise. Its private source and destination form a two-state
weighted walk; the shared sources need not match consecutively in that walk. -/
namespace MalkisFlux

abbrev LocalRule := Bool → Bool → Int → Prop

inductive Walk (E : LocalRule) : Bool → Bool → Int → Prop
  | nil (v) : Walk E v v 0
  | cons {a b c x y} : E a b x → Walk E b c y → Walk E a c (x+y)

def PositiveCycle (E : LocalRule) : Prop :=
  (∃ b z, E b b z ∧ 0<z) ∨ (∃ p q, E false true p ∧ E true false q ∧ 0<p+q)

def potential (d : Int) (b : Bool) : Int := if b then d else 0

theorem bounded_edges (E : LocalRule) (bound : ∀ a b w, E a b w → -1 ≤ w ∧ w ≤ 1)
    (noCycle : ¬ PositiveCycle E) :
    ∃ d : Int, -1≤d ∧ d≤1 ∧ ∀ a b w, E a b w → w ≤ potential d b - potential d a := by
  have loop (b w) (h : E b b w) : w≤0 := by
    by_contra! pos
    exact noCycle (Or.inl ⟨b,w,h,pos⟩)
  have pair (x y) (h : E false true x) (h' : E true false y) : x+y≤0 := by
    by_contra! pos
    exact noCycle (Or.inr ⟨x,y,h,h',pos⟩)
  by_cases hp : E false true 1
  · refine ⟨1,by decide,by decide,?_⟩
    intro a b w he
    cases a <;> cases b <;> simp [potential]
    · exact loop _ _ he
    · exact (bound _ _ _ he).2
    · have := pair _ _ hp he; omega
    · exact loop _ _ he
  by_cases hm : E true false 1
  · refine ⟨-1,by decide,by decide,?_⟩
    intro a b w he
    cases a <;> cases b <;> simp [potential]
    · exact loop _ _ he
    · have := pair _ _ he hm; omega
    · exact (bound _ _ _ he).2
    · exact loop _ _ he
  · refine ⟨0,by decide,by decide,?_⟩
    intro a b w he
    have hi := (bound _ _ _ he).2
    cases a <;> cases b <;> simp [potential]
    · exact loop _ _ he
    · by_contra! hw; exact hp (by rwa [show w=1 by omega] at he)
    · by_contra! hw; exact hm (by rwa [show w=1 by omega] at he)
    · exact loop _ _ he

theorem telescopes {E : LocalRule} {d : Int}
    (p : ∀ a b w, E a b w → w ≤ potential d b - potential d a)
    {s t z} (h : Walk E s t z) : z ≤ potential d t - potential d s := by
  induction h with
  | nil => omega
  | cons edge _ ih => have := p _ _ _ edge; omega

theorem cycle_of_flux {E : LocalRule} (bound : ∀ a b w, E a b w → -1≤w ∧ w≤1)
    {s t z} (h : Walk E s t z) (large : 2≤z) : PositiveCycle E := by
  by_contra missing
  obtain ⟨d,lo,hi,p⟩ := bounded_edges E bound missing
  have hw := telescopes p h
  cases s <;> cases t <;> simp [potential] at hw <;> omega

abbrev State := Bool × Bool
abbrev Edge := State × State

def flux (e : Edge) : Int := (e.1.1.toNat : Int) - e.2.1.toNat

/-- A physical path using only the specified controller edges and fresh up
workers. The indices count the workers and the total number of moves. -/
inductive PumpPath (E : List Edge) : State → State → Nat → Nat → Prop
  | nil (s) : PumpPath E s s 0 0
  | core {s t v u n} : (s,t) ∈ E → PumpPath E t v u n → PumpPath E s v u (n+1)
  | up {l v u n} : PumpPath E (true,l) v u n → PumpPath E (false,l) v (u+1) (n+1)

def search (E : List Edge) : Nat → Nat → State → State → Bool
  | 0, u, s, t => (u==0 && s==t)
  | k+1,u,s,t => (u==0 && s==t) ||
      E.any (fun e => e.1==s && search E k u e.2 t) ||
      (!s.1 && 0<u && search E k (u-1) (true,s.2) t)

theorem search_sound {E : List Edge} {k u s t} (ok : search E k u s t = true) :
    ∃ j≤k, PumpPath E s t u j := by
  induction k generalizing s u with
  | zero =>
    simp [search] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨0,by omega,.nil _⟩
  | succ k ih =>
    simp only [search,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      Bool.not_eq_true',decide_eq_true_eq] at ok
    rcases ok with ((⟨rfl,rfl⟩|⟨e,mem,hs,works⟩)|⟨⟨hg,hu⟩,works⟩)
    · exact ⟨0,by omega,.nil _⟩
    · obtain ⟨j,hj,walk⟩ := ih works
      refine ⟨j+1,by omega,.core ?_ walk⟩
      simpa [←hs] using mem
    · obtain ⟨j,hj,walk⟩ := ih works
      obtain ⟨g,l⟩ := s
      simp only at hg
      subst g
      have hu' : u-1+1=u := by omega
      exact ⟨j+1,by omega,hu' ▸ PumpPath.up walk⟩

set_option maxRecDepth 100000 in
theorem one_edge : ∀ e : Edge, e.1.2=e.2.2 → 0<flux e →
    search [e] 6 2 e.1 e.1=true := by decide

set_option maxRecDepth 100000 in
theorem two_edges : ∀ e f : Edge, e.2.2=f.1.2 → f.2.2=e.1.2 → 0<flux e+flux f →
    search [e,f] 6 2 e.1 e.1=true ∨ search [e,f] 6 2 f.1 f.1=true := by decide

def recorded (E : List Edge) : LocalRule := fun a b w =>
  ∃ e ∈ E, e.1.2=a ∧ e.2.2=b ∧ flux e=w

theorem flux_bound (e : Edge) : -1 ≤ flux e ∧ flux e ≤ 1 := by
  obtain ⟨⟨g,l⟩,h,k⟩ := e
  cases g <;> cases h <;> simp [flux]

theorem PumpPath.mono {E F : List Edge} (sub : ∀ e∈E, e∈F) {s t u k}
    (p : PumpPath E s t u k) : PumpPath F s t u k := by
  induction p with
  | nil s => exact .nil s
  | core h _ ih => exact .core (sub _ h) ih
  | up _ ih => exact .up ih

/-- The insertion starts at an actual edge source of the recorded walk. -/
theorem anchored {E : List Edge} {s t : Bool} {w : Int}
    (run : Walk (recorded E) s t w) (large : 2 ≤ w) :
    ∃ e ∈ E, ∃ k ≤ 6, PumpPath E e.1 e.1 2 k := by
  have bounded : ∀ a b z, recorded E a b z → -1 ≤ z ∧ z ≤ 1 := by
    rintro a b z ⟨e,_,_,_,rfl⟩
    exact flux_bound e
  rcases cycle_of_flux bounded run large with ⟨b,z,⟨e,mem,src,dst,weight⟩,pos⟩ |
    ⟨p,q,⟨e,me,es,et,ew⟩,⟨f,mf,fs,ft,fw⟩,pos⟩
  · obtain ⟨k,hk,path⟩ := search_sound (one_edge e (src.trans dst.symm) (by omega))
    exact ⟨e,mem,k,hk,path.mono (by simpa using mem)⟩
  · have sub : ∀ z∈[e,f], z∈E := by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl|rfl <;> assumption
    rcases two_edges e f (et.trans fs.symm) (ft.trans es.symm) (by omega) with he|hf
    · obtain ⟨k,hk,path⟩ := search_sound he
      exact ⟨e,me,k,hk,path.mono sub⟩
    · obtain ⟨k,hk,path⟩ := search_sound hf
      exact ⟨f,mf,k,hk,path.mono sub⟩

#print axioms anchored
#print axioms cycle_of_flux
#print axioms search_sound
#print axioms one_edge
#print axioms two_edges
end MalkisFlux
