import AnchorBridge
import DemotionDomain
namespace MalkisMonotone
open MalkisFlux MalkisTrace MalkisAnchor MalkisReplace

def Extends (P Q : Program) := ∀ i e, P i e → Q i e

theorem exec {P Q s t w} (h : Extends P Q) (p : Exec P s w t) : Exec Q s w t := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih =>
    apply Exec.cons _ ih
    cases a with
    | inner s i dest good => exact .inner _ _ _ (h _ _ good)
    | up => exact .up _
    | down => exact .down _

theorem cost {P Q z t u d v k} (h : Extends P Q)
    (b : boundedSupport P z t u d v k) : boundedSupport Q z t u d v k := by
  obtain ⟨w,run,rest⟩ := b
  exact ⟨w,exec h run,rest⟩

def Increasing (F : Answer) := ∀ P Q p s v, Extends P Q → F P p s v → F Q p s v

theorem plain_mono {F P Q} (increasing : Increasing F) (ht : Extends P Q) {s v u d} :
    plain F P s v u d → plain F Q s v u d := by
  apply increasing _ _ _ _ _ ht

theorem add_mono {F P Q} (g : Increasing F) (ext : Extends P Q) {s v u d e} :
    add F P s v u d e → add F Q s v u d e := by
  obtain ⟨⟨x,l⟩,y,k⟩ := e
  cases x <;> cases y <;> exact plain_mono g ext

theorem outsider {F P Q R S s v u d o} (g : Increasing F) (ext : Extends P Q)
    (hr : ∀ e, R e → S e) :
    demoted F P s v u d R o → demoted F Q s v u d S o := by
  rintro (⟨eq,h⟩|⟨e,h,ne,src,dst,ok⟩)
  · exact .inl ⟨eq,plain_mono g ext h⟩
  · exact .inr ⟨e,hr _ h,ne,src,dst,add_mono g ext ok⟩

theorem replace {P Q} (ext : Extends P Q) (i : I) (E : Edge → Prop) :
    Extends (Function.update P i E) (Function.update Q i E) := by
  intro j e
  by_cases h : j=i
  · subst j; simp
  · simpa [h] using ext j e

def conclusion (F : Answer) (P : Program) (u d : Nat) (v : Bool) (l : I → Bool)
    (e f : Edge) : Prop :=
  demoted F P (f.2.1,l) v u d (two e f) f.2.2 ∨
    ∃ i : I, demoted F (Function.update P i (two e f))
      (f.2.1,Function.update l i f.2.2) v u d (P i) (l i)

theorem conclusion_mono {F P Q} (g : Increasing F) (ext : Extends P Q) {s v u d e f} :
    conclusion F P u d v s e f → conclusion F Q u d v s e f := by
  rintro (keep|⟨i,swap⟩)
  · exact .inl (outsider g ext (fun _ => id) keep)
  · exact .inr ⟨i,outsider g (replace ext _ _) (ext i) swap⟩

#print axioms conclusion_mono
#print axioms cost
end MalkisMonotone
