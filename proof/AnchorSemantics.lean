import AnchorBridge

/-! Interface between the finite certificate and the path semantics. A
proposed finite table only needs transition closure in the forward direction.
For the reverse direction a bounded path from each true entry suffices. -/
namespace MalkisFinite
open MalkisTrace MalkisMachine MalkisLift MalkisAnchor MalkisCounters

abbrev Grid := Nat → Nat → Config → Bool → Prop

structure Forward (P : Program) (z : I → Bool) (F : Grid) : Prop where
  init : F 0 0 (false,z) false
  core : ∀ u≤9, ∀ d≤9, ∀ s t v, Core P s t → F u d s v → F u d t (v || t.1)
  up : ∀ u<9, ∀ d≤9, ∀ l v, F u d (false,l) v → F (u+1) d (true,l) true
  down : ∀ u≤9, ∀ d<9, ∀ l v, F u d (true,l) v → F u (d+1) (false,l) true
  forget : ∀ u≤9, ∀ d≤9, ∀ s, F u d s true → F u d s false

theorem completeness {P z F} (ok : Forward P z F) {u d s v k}
    (path : Path z (Core P) u d s v k) (hu : u≤9) (hd : d≤9) : F u d s v := by
  induction path with
  | start => exact ok.init
  | inner _ edge ih => exact ok.core _ hu _ hd _ _ _ edge (ih hu hd)
  | up _ ih => exact ok.up _ (by omega) _ hd _ _ (ih (by omega) hd)
  | down _ ih => exact ok.down _ hu _ (by omega) _ _ (ih hu (by omega))

theorem any_complete {P z F} (ok : Forward P z F) {u d t v}
    (p : Support z (Core P) u d t v) (hu : u≤9) (hd : d≤9) : F u d t v := by
  obtain ⟨b,k,run,req⟩ := p
  have h := completeness ok run hu hd
  cases b <;> cases v
  · exact h
  · have := req rfl; contradiction
  · exact ok.forget u hu d hd t h
  · exact h

def copies (F : Grid) (u d : Nat) (s : Config) (v : Bool) :=
  F (fold 5 u d).1 (fold 5 u d).2 s v

def folded_step (F : Grid) (a b : Nat) : Prop :=
  ∀ x, (copies F a b (false,x) false → copies F (a+1) b (true,x) false) ∧
    (copies F a b (true,x) false → copies F a (b+1) (false,x) false)

theorem short_to_support {P z u d t v k} (h : boundedSupport P z t u d v k) :
    Support z (Core P) u d t v := by
  obtain ⟨w,run,rfl,rfl,req,_⟩ := h
  exact ⟨_,_,path_of_exec run,req⟩

theorem short_of_checks {P z F} (forward : Forward P z F)
    (witness : ∀ u≤9, ∀ d≤9, ∀ t v, F u d t v → boundedSupport P z t u d v (limit u d v))
    (closures : ∀ m≤3, ∀ h≤7, folded_step F (m+h) m ∧ folded_step F m (m+h))
    {s w v} (r : Exec P (false,z) w s) (need : v=true → visited w=true) :
    boundedSupport P z s (ups w) (downs w) v (limit (ups w) (downs w) v) := by
  have same (u d s v) : Tag z (Core P) u d s v ↔ copies F u d s v := by
    obtain ⟨a,b⟩ := fold_bound u d
    exact ⟨fun x => any_complete forward x a b,fun x => short_to_support (witness _ a _ b _ _ x)⟩
  have bridge (a b) (ok : folded_step F a b) : ArcClosure z (Core P) a b := by
    intro x
    exact ⟨fun src => (same ..).mpr ((ok x).1 ((same ..).mp src)),
      fun src => (same ..).mpr ((ok x).2 ((same ..).mp src))⟩
  apply shrink (fun m hm h hh => ⟨bridge _ _ (closures m hm h hh).1,bridge _ _ (closures m hm h hh).2⟩)
      (fun u hu d hd t v p => witness u hu d hd t v (any_complete forward p hu hd)) r need

theorem limit_eq (u d : Nat) (v : Bool) : limit u d v=cap u d := by
  unfold limit
  split
  next h =>
    have hu : u=0 := by omega
    have hd : d=0 := by omega
    simp [hu,hd,cap]
  next => rfl

/-- A kept neutral ticket adds one move and consumes one outside thread;
unused threads are allowed. This is the final arithmetic for the original
three-times-thread-count bound, including the compulsory-visit case. -/
theorem final_cost {u d neutral n : Nat} {v : Bool}
    (actors : 3+u+d+neutral≤n) (five : 5≤n) :
    limit u d v+neutral≤3*n := by
  rw [limit_eq]; unfold cap; omega

#print axioms final_cost
#print axioms short_of_checks
end MalkisFinite
