import PumpTrace
import FoldThree

/-! Cost-preserving extension from folded representatives to arbitrary natural
worker counts, including unbalanced instances of either sign. -/
namespace MalkisLift
open MalkisTrace MalkisCounters

def cap (u d : Nat) := max (3*(3+u+d)) (13+u+d)
def Short (P : Program) (s t : Config) (u d : Nat) :=
  ∃ w, Exec P s w t ∧ ups w=u ∧ downs w=d ∧ w.length≤cap u d

theorem balanced {P s t u d} (p : Short P s t u d) : Short P s t (u+1) (d+1) := by
  obtain ⟨w,run,uw,dw,len⟩ := p
  obtain ⟨g,x⟩ := s
  cases g
  · refine ⟨.up::.down::w,.cons (.up _) (.cons (.down _) run),?_,?_,?_⟩
    · simpa [ups] using uw
    · simpa [downs] using dw
    · simp only [List.length_cons]; simp only [cap] at len ⊢; omega
  · refine ⟨.down::.up::w,.cons (.down _) (.cons (.up _) run),?_,?_,?_⟩
    · simpa [ups] using uw
    · simpa [downs] using dw
    · simp only [List.length_cons]; simp only [cap] at len ⊢; omega

theorem more_balanced {P s t u d} (p : Short P s t u d) (a : Nat) :
    Short P s t (u+a) (d+a) := by
  induction a with
  | zero => exact p
  | succ a ih => exact balanced ih

theorem more_up {P s t u d} (p : Short P s t u d) (h : d+5≤u) (a : Nat) :
    Short P s t (u+2*a) d := by
  induction a with
  | zero => simpa using p
  | succ a ih =>
    obtain ⟨w,run,uw,dw,len⟩ := ih
    obtain ⟨v,path,vu,vd,vl⟩ := pumpUp run (by omega)
    exact ⟨v,path,by omega,vd.trans dw,by unfold cap at *; omega⟩

theorem more_down {P s t u d} (p : Short P s t u d) (h : u+5≤d) (a : Nat) :
    Short P s t u (d+2*a) := by
  induction a with
  | zero => simpa using p
  | succ a ih =>
    obtain ⟨w,run,uw,dw,len⟩ := ih
    obtain ⟨v,path,vd,vu,vl⟩ := pumpDown run (by omega)
    exact ⟨v,path,vu.trans uw,by omega,by unfold cap at *; omega⟩

theorem inc_data (x : Nat) : x=clip 5 x ∨ ∃ q, x=clip 5 x+2*q ∧ 5≤clip 5 x := by
  by_cases h : x≤5
  · exact .inl (by simp [clip,h])
  · exact .inr ⟨(x-5)/2,by simp [clip,h]; omega,by simp [clip,h]⟩

theorem major_short {P s t} (m h : Nat)
    (p : Short P s t (min m 3+clip 5 h) (min m 3)) : Short P s t (m+h) m := by
  have grow : Short P s t (min m 3+h) (min m 3) := by
    rcases inc_data h with he|⟨q,he,hq⟩
    · simpa only [← he] using p
    · convert more_up p (by omega) q using 1 <;> omega
  convert more_balanced grow (m-min m 3) using 1 <;> omega

theorem minor_short {P s t} (m h : Nat)
    (p : Short P s t (min m 3) (min m 3+clip 5 h)) : Short P s t m (m+h) := by
  have grow : Short P s t (min m 3) (min m 3+h) := by
    rcases inc_data h with he|⟨q,he,hq⟩
    · simpa only [← he] using p
    · convert more_down p (by omega) q using 1 <;> omega
  convert more_balanced grow (m-min m 3) using 1 <;> omega

theorem from_finite {P s t u d} (anchor : Short P s t (fold 5 u d).1 (fold 5 u d).2) :
    Short P s t u d := by
  rcases le_total d u with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact major_short d k (by simpa only [major] using anchor)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact minor_short u k (by simpa only [minor] using anchor)

#print axioms from_finite
end MalkisLift
