import OMAStatements.S_oeis_a290642

namespace MalkisDiameter
open OMA.S_oeis_a290642

/-- A specified actor executes an effective step in the registered program. -/
def Acts {n} (P : Program n) (i : Fin n) (s t : State n) : Prop :=
  P i (s.1, s.2 i) (t.1,t.2 i) ∧ (∀ j, j ≠ i → s.2 j = t.2 j) ∧ s ≠ t

/-- Witnesses store the most recent actor at the head of the list. -/
inductive Run {n} (P : Program n) (s : State n) : List (Fin n) → State n → Prop
  | start : Run P s [] s
  | extend {xs u t i} : Run P s xs u → Acts P i u t → Run P s (i::xs) t

theorem prepend {n} {P : Program n} {s u t} {i} {xs}
    (a : Acts P i s u) (h : Run P u xs t) : Run P s (xs++[i]) t := by
  induction h with
  | start => exact .extend .start a
  | extend _ edge ih => exact .extend ih edge

theorem extract {n} {P : Program n} {k s t}
    (p : PathLength P k s t) : ∃ xs, Run P s xs t := by
  induction k generalizing s with
  | zero =>
    change s = t at p
    subst t
    exact ⟨[],.start⟩
  | succ k ih =>
    obtain ⟨u,⟨i,enabled,rest⟩,tail⟩ := p
    obtain ⟨xs,h⟩ := ih tail
    by_cases trivial : s = u
    · subst u
      exact ⟨xs,h⟩
    · exact ⟨_,prepend ⟨enabled,rest,trivial⟩ h⟩

theorem path_extend {n} {P : Program n} {k s u t} (p : PathLength P k s u)
    (h : Step P u t) : PathLength P (k+1) s t := by
  induction k generalizing s with
  | zero =>
    change s = u at p
    subst u
    exact ⟨t,h,rfl⟩
  | succ k ih =>
    obtain ⟨x,hx,q⟩ := p
    exact ⟨x,hx,ih q⟩

theorem realize {n} {P : Program n} {s t xs} (q : Run P s xs t) :
    PathLength P xs.length s t := by
  induction q with
  | start => rfl
  | extend _ h ih => exact path_extend ih ⟨_,h.1,h.2.1⟩

def SingleOutside {n} (C : Finset (Fin n)) (xs : List (Fin n)) : Prop :=
  ∀ i, i ∉ C → xs.count i ≤ 1

def Normal {n} (P : Program n) (s t : State n) : Prop :=
  ∃ C : Finset (Fin n), C.card = 3 ∧ ∃ xs, Run P s xs t ∧ SingleOutside C xs

/-- An outside actor whose next effective move is its second use.
This is the precise last-step obligation for the finite replacement argument. -/
def Repair {n} (P : Program n) (s : State n) : Prop :=
  ∀ C : Finset (Fin n), C.card = 3 → ∀ xs u t i, Run P s xs u →
    SingleOutside C xs → i ∉ C → xs.count i = 1 → Acts P i u t → Normal P s t

theorem normalize {n} (hn : 3 ≤ n) {P : Program n} {s}
    (repair : Repair P s) {t original} (path : Run P s original t) : Normal P s t := by
  induction path with
  | start =>
    obtain ⟨C,_,hc⟩ := Finset.exists_subset_card_eq (s:= (Finset.univ : Finset (Fin n)))
      (n:=3) (by simpa using hn)
    exact ⟨C,hc,[],.start,by simp [SingleOutside]⟩
  | @extend xs u t i prev act ih =>
    obtain ⟨C,hC,ys,run,hs⟩ := ih
    by_cases inside : i ∈ C
    · refine ⟨C,hC,i::ys,.extend run act,?_⟩
      intro j hj
      have ne : i ≠ j := fun eq => hj (eq ▸ inside)
      simpa [List.count_cons,ne,Ne.symm ne] using hs j hj
    · by_cases used : ys.count i = 1
      · exact repair C hC ys u t i run hs inside used act
      · have unused : ys.count i = 0 := by have := hs i inside; omega
        refine ⟨C,hC,i::ys,.extend run act,?_⟩
        intro j hj
        by_cases eq : i = j
        · subst j
          simp [unused]
        · simpa [List.count_cons,eq,Ne.symm eq] using hs j hj

theorem registered_upper_from_local {n} (hn : 5 ≤ n) {k : Nat}
    (repair : ∀ (P : Program n) s, Repair P s)
    (short : ∀ (P : Program n) s t, Normal P s t →
      ∃ xs, Run P s xs t ∧ xs.length ≤ 3*n)
    (hk : k ∈ AttainableLengths n) : k ≤ 3*n := by
  obtain ⟨P,s,t,least⟩ := hk
  obtain ⟨xs,path⟩ := extract least.1
  have normal := normalize (by omega) (repair P s) path
  obtain ⟨ys,h,lim⟩ := short P s t normal
  exact (least.2 (realize h)).trans lim

#print axioms registered_upper_from_local
end MalkisDiameter
