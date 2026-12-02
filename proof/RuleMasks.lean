import FiniteInterface
import MonotonePrograms

namespace MalkisMasks
open MalkisTrace MalkisFlux MalkisEncoding MalkisMonotone MalkisProjection MalkisAnchor
open MalkisInterface MalkisGrid MalkisReplace MalkisMeaning MalkisCounters MalkisFinite

abbrev Mask := Fin (2^36)
def rules (p : Mask) : MalkisTrace.Program := fun i e => e.1≠e.2 ∧ p.val.testBit (idx i e)=true

theorem boundPack {w : List Nat} (lim : ∀ j∈w, j < 36) : pack w < 2^36 := by
  induction w with
  | nil => decide
  | cons j rest ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (lim _ (.head _)))
      (ih fun k hk => lim k (.tail _ hk))

noncomputable def encode (P : MalkisTrace.Program) : Mask :=
  ⟨mask P,boundPack (by
    intro j hj
    have h : j∈active P := Finset.mem_toList.mp hj
    classical
    obtain ⟨⟨i,e⟩,mem,rfl⟩ := Finset.mem_image.mp h
    exact inside _ _ (Finset.mem_filter.mp mem).2.1)⟩

theorem rule_exact {P i e} (eff : e.1≠e.2) : rules (encode P) i e ↔ P i e :=
  ⟨fun ⟨_,b⟩ => (faithful P i e eff).mp b,fun yes => ⟨eff,(faithful P i e eff).mpr yes⟩⟩

theorem encode_ext {P Q : MalkisTrace.Program}
    (h : ∀ i e, e.1≠e.2 → (P i e ↔ Q i e)) : mask P=mask Q := by
  classical
  have eq : active P=active Q := by
    ext j
    simp only [active,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,⟨ne,ok⟩,he⟩; exact ⟨x,⟨ne,(h _ _ ne).mp ok⟩,he⟩
    · rintro ⟨x,⟨ne,ok⟩,he⟩; exact ⟨x,⟨ne,(h _ _ ne).mpr ok⟩,he⟩
  simp only [mask,eq]

theorem repl_mask (P : MalkisTrace.Program) : mask (rules (encode P))=mask P :=
  encode_ext fun _ _ => rule_exact

theorem table_ext {P Q : MalkisTrace.Program} (h : mask P=mask Q) (p s v) :
    table P p s v ↔ table Q p s v := by simp only [table,copies,grid,h]

theorem core_masks (input : ∀ p : Mask, ∀ u ≤ 9, ∀ d ≤ 9, ∀ s t v,
    Core (rules p) s t → table (rules p) (u,d) s v →
    table (rules p) (u,d) t (v || t.1)) : CoreChecks := by
  intro P u hu d hd s t v edge ante
  obtain ⟨i,e,a⟩ := edge
  cases a with
  | inner s i dest allowed =>
    by_cases loop : (entry s i)=dest
    · subst dest; rw [entry_place]
      by_cases b : s.1=true
      · exact ⟨ante.1,fun _ _ eq => by simp [b] at eq⟩
      · have v0 := Bool.eq_false_iff.mpr b
        simpa [v0] using ante
    · have maskEq := repl_mask P
      have legal := Legal.inner (P:=rules (encode P)) s i dest ((rule_exact loop).mpr allowed)
      have endAt := input (encode P) u hu d hd _ _ v ⟨i,_,legal⟩ ((table_ext maskEq ..).mpr ante)
      exact (table_ext maskEq ..).mp endAt

theorem witness_masks (input : ∀ p : Mask, ∀ u ≤ 9, ∀ d ≤ 9, ∀ t v,
    table (rules p) (u,d) t v →
    boundedSupport (rules p) initial t u d v (limit u d v)) : WitnessChecks := by
  intro P u hu d hd t v h
  have anchor := input (encode P) u hu d hd t v ((table_ext (repl_mask P) ..).mpr h)
  exact cost (fun i e h => (rule_exact h.1).mp h) anchor

theorem add_ext {P Q : MalkisTrace.Program} (same : mask P=mask Q) (s v u d) (e : Edge) :
    add table P s v u d e ↔ add table Q s v u d e := by
  obtain ⟨⟨a,b⟩,c,f⟩ := e
  cases a <;> cases c <;> exact table_ext same .. 

theorem demote_ext {P Q : MalkisTrace.Program} (same : mask P=mask Q) {R S : Edge → Prop}
    (ok : ∀ e, R e → S e) {s v u d o} :
    demoted table P s v u d R o → demoted table Q s v u d S o := by
  rintro (⟨idle,h⟩|⟨e,r,ne,src,dst,h⟩)
  · exact .inl ⟨idle,(table_ext same ..).mp h⟩
  · exact .inr ⟨e,ok _ r,ne,src,dst,(add_ext same ..).mp h⟩

theorem replace_masks {P : MalkisTrace.Program} {u d v l e f}
    (h : obligation table (rules (encode P)) u d v l e f) : obligation table P u d v l e f := by
  intro before
  have eq := repl_mask P
  rcases h ((add_ext eq ..).mpr before) with keep|⟨i,change⟩
  · exact .inl (demote_ext eq (fun _ => id) keep)
  · have eq' : mask (Function.update (rules (encode P)) i (two e f)) =
        mask (Function.update P i (two e f)) := by
      apply encode_ext
      intro j x ne
      by_cases hij : j=i
      · subst j; simp
      · simpa [hij] using (rule_exact (P:=P) (i:=j) ne)
    exact .inr ⟨i,demote_ext eq' (fun x hx => (rule_exact hx.1).mp hx) change⟩

abbrev MaskRepairs := ∀ m ≤ 3, ∀ h ≤ 7, ∀ p : Mask, ∀ v l e f,
  e.1≠e.2 → f.1≠f.2 → e.1.2=false → e.2.2=f.1.2 →
  obligation table (rules p) (m+h) m v l e f ∧ obligation table (rules p) m (m+h) v l e f

theorem all_replacements (cert : MaskRepairs) : ReplacementChecks := by
  intro m hm h hh P v l e f a b c d
  obtain ⟨x,y⟩ := cert m hm h hh (encode P) v l e f a b c d
  exact ⟨replace_masks x,replace_masks y⟩

#print axioms core_masks
#print axioms witness_masks
#print axioms all_replacements
end MalkisMasks
