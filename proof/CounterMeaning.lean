import DemotionDomain
import AnchorSemantics

namespace MalkisMeaning
open MalkisReplace MalkisFinite MalkisAnchor MalkisTrace MalkisMachine MalkisCounters MalkisLift

def initial : I → Bool := fun _ => false
def exactSupport (P : Program) (s : Config) (v : Bool) (u d : Nat) :=
  Support initial (Core P) u d s v

structure Checked (F : Answer) : Prop where
  forward : ∀ P, Forward P initial (fun u d => F P (u,d))
  witness : ∀ P u, u ≤ 9 → ∀ d, d ≤ 9 → ∀ t v,
    F P (u,d) t v → boundedSupport P initial t u d v (limit u d v)
  worker : ∀ P m, m ≤ 3 → ∀ h, h ≤ 7 →
    folded_step (fun u d => F P (u,d)) (m+h) m ∧ folded_step (fun u d => F P (u,d)) m (m+h)

theorem equivalence {F} (checks : Checked F) (P) (u d) (s) (v) :
    Tag initial (Core P) u d s v ↔ copies (fun a b => F P (a,b)) u d s v := by
  obtain ⟨a,b⟩ := fold_bound u d
  exact ⟨fun x => any_complete (checks.forward P) x a b,
    fun x => short_to_support (checks.witness P _ a _ b _ _ x)⟩

theorem workerClosure {F} (checks : Checked F) P m (hm : m ≤ 3) h (hh : h ≤ 7) :
    ArcClosure initial (Core P) (m+h) m ∧ ArcClosure initial (Core P) m (m+h) := by
  have transfer a b (ok : folded_step (fun u d => F P (u,d)) a b) :
      ArcClosure initial (Core P) a b := by
    intro x
    exact ⟨fun p => (equivalence checks ..).mpr ((ok x).1 ((equivalence checks ..).mp p)),
      fun p => (equivalence checks ..).mpr ((ok x).2 ((equivalence checks ..).mp p))⟩
  obtain ⟨x,y⟩ := checks.worker P m hm h hh
  exact ⟨transfer _ _ x,transfer _ _ y⟩

/-- A folded, flag-normalized replacement lookup describes actual
unrestricted worker counts in both directions. -/
theorem plain_iff {F} (checks : Checked F) (P) (s) (v) (u d) :
    plain F P s v u d ↔ exactSupport P s v u d := by
  by_cases zero : u+d=0
  · have hu : u=0 := by omega
    have hd : d=0 := by omega
    subst u; subst d
    exact (equivalence checks P 0 0 s v).symm
  · have positive : 0 < u+d := by omega
    have fp := folded_pos positive
    have nz : fold 5 u d≠(0,0) := by intro e; simp [e] at fp
    have norm : plain F P s v u d ↔ copies (fun a b => F P (a,b)) u d s false := by
      simp [plain,query,copies,nz]
    rw [norm,← equivalence checks]
    constructor
    · intro p
      obtain ⟨a,b⟩ := fold_bound u d
      obtain ⟨w,r,uw,dw,_,lim⟩ := checks.witness P _ a _ b s false
        (any_complete (checks.forward P) p a b)
      have long := from_finite (P:=P) (u:=u) (d:=d)
        (show Short P (false,initial) s (fold 5 u d).1 (fold 5 u d).2 from
          ⟨w,r,uw,dw,by simpa only [limit_eq] using lim⟩)
      obtain ⟨ws,rs,hs,ds,_⟩ := long
      have path := path_of_exec rs
      rw [hs,ds] at path
      exact ⟨_,_,path,fun _ => visits path (.inl positive)⟩
    · rintro ⟨seen,k,path,_⟩
      exact forget (project (workerClosure checks P) path)

#print axioms plain_iff
end MalkisMeaning
