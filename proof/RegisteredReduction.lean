import LabelledRepair
import ClockLower

namespace MalkisRegistered
open MalkisTrace MalkisFlux MalkisLedger MalkisProjection MalkisReplace MalkisMeaning MalkisAnchor
open MalkisLabelled MalkisReplay MalkisDecode MalkisDiameter MalkisRepair MalkisSwap MalkisZero
open MalkisMachine MalkisFinite OMA.S_oeis_a290642

theorem fresh_transition {F} (checks : Checked F) (R : MalkisTrace.Program)
    (u d : Nat) (v a b l k m) (prev : plain F R (a,l) v u d) :
    add F R (b,l) v u d ((a,k),(b,m)) := by
  obtain ⟨seen,len,run,vis⟩ := (plain_iff checks ..).mp prev
  cases a <;> cases b
  · exact prev
  · exact (plain_iff checks ..).mpr ⟨_,_,.up run,by simp⟩
  · exact (plain_iff checks ..).mpr ⟨_,_,.down run,by simp⟩
  · exact (plain_iff checks ..).mpr ⟨seen,len,run,fun _ => visits run (.inr rfl)⟩

theorem core_transition {n} {P : Native n} {s t : Full n} (c : Index n) (i : I)
    (act : Acts P (c i) s t) : Core (subprog c P) (projectState c s) (projectState c t) := by
  let dest := (t.1,t.2 (c i))
  have h := Legal.inner (P:=subprog c P) (projectState c s) i dest act.1
  have done : place (projectState c s) i dest=projectState c t := by
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j=i
    · subst j; simp [place,dest,projectState]
    · simpa [place,hj,projectState] using act.2.1 (c j) (fun eq => hj (c.injective eq))
  exact ⟨i,_,done ▸ h⟩

theorem normal_run {n F} (checks : Checked F) (all : AllRepairs F)
    (hn : 3 ≤ n) {P : Native n} {xs t} (run : Run P (zero n) xs t) : normal F P t := by
  induction run with
  | start =>
    let c : Index n := ⟨Fin.castLE hn,Fin.castLE_injective hn⟩
    have bk : Book P (zero n) (member c) [] :=
      ⟨by simp,by simp,by simp,by simp [zero]⟩
    exact ⟨c,[],bk,(plain_iff checks ..).mpr ⟨false,0,.start,fun h => h⟩⟩
  | @extend xs s t x p act ih =>
    obtain ⟨c,w,bk,h⟩ := ih
    by_cases isCore : member c x
    · obtain ⟨i,rfl⟩ := isCore
      have edge := core_transition c i act
      obtain ⟨seen,k,old,vis⟩ := (plain_iff checks ..).mp h
      have book := bk.change (t':=t) (fun _ => Iff.rfl) (fun j hj =>
        act.2.1 j (fun eq => hj ⟨i,eq.symm⟩))
      exact ⟨c,w,book,(plain_iff checks ..).mpr
        ⟨_,_,.inner old edge,fun h => by simp [vis h]⟩⟩
    · by_cases used : x∈w.map Event.actor
      · exact second_use checks all isCore act bk h used
      · have bit : s.2 x=false := Bool.eq_false_iff.mpr (fun eq => used (bk.covers x isCore eq))
        let e : Event n := ⟨x,(s.1,s.2 x),(t.1,t.2 x)⟩
        have book := (bk.exemptUnused x used).change (t':=t) (fun _ => Iff.rfl)
          (fun j hj => act.2.1 j (fun eq => hj (.inr eq)))
        have valid : Book P t (member c) (e::w) := book.insert isCore act.1 bit rfl (different act)
        refine ⟨c,e::w,valid,(insert_iff e w).mpr ?_⟩
        have equal : projectState c t=(t.1,(projectState c s).2) :=
          Prod.ext rfl (project_unchanged isCore act).symm
        rw [equal]
        exact fresh_transition checks _ _ _ _ _ _ _ _ _ h

theorem normal_bound {n F} (checks : Checked F) (hn : 5 ≤ n) {P : Native n} {t}
    (normalForm : normal F P t) : ∃ k ≤ 3*n, PathLength P k (zero n) t := by
  obtain ⟨c,tickets,bk,run⟩ := normalForm
  obtain ⟨seen,k,path,wants⟩ := (plain_iff checks ..).mp run
  obtain ⟨w,r,u,d,v,len⟩ := exec_of_path path
  have descr : Description P (zero n) t := {
    core := c, tickets := tickets, away := fun e he i eq => bk.apart e he ⟨i,eq.symm⟩,
    unique := bk.once, enabled := fun e m => (bk.valid e m).1,
    ends := fun j out => bk.privateOk (fun ⟨i,h⟩ => out i h),
    trace := w, runs := r, up := u.symm, down := d.symm,
    visit := fun h => v.trans (wants (decide_eq_true h)) }
  apply bound hn rfl descr
  exact fun t w v h need => short_of_checks (checks.forward _) (checks.witness _) (checks.worker _) h need

/-- The original registered proposition follows from finite grid checks and
the finite replacement certificate. There is no assumption about labelled
programs, their reachable states, or the number of threads. -/
theorem registered_of_finite {F : Answer} (checks : Checked F)
    (replacement : ∀ m ≤ 3, ∀ h ≤ 7, ∀ P v l e f,
      e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 →
      obligation F P (m+h) m v l e f ∧ obligation F P m (m+h) v l e f) :
    ∀ n : Nat, 5 ≤ n → IsGreatest (AttainableLengths n) (3*n) := by
  intro n hn
  refine ⟨MalkisClock.attainment (by omega),?_⟩
  rintro k ⟨P,s,t,least⟩
  have start := (exact_length P s t k).mp least.1
  obtain ⟨xs,run⟩ := extract start
  obtain ⟨j,b,h⟩ := normal_bound checks hn (normal_run checks (finite_to_all replacement) (by omega) run)
  exact (least.2 ((exact_length P s t j).mpr h)).trans b

#print axioms normal_run
#print axioms registered_of_finite
end MalkisRegistered
