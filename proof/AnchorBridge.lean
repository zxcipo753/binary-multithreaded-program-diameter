import LiftBound
import CounterMachine

namespace MalkisAnchor
open MalkisTrace MalkisLift MalkisMachine MalkisCounters

def Core (P : Program) (s t : Config) := ∃ i e, Legal P s (.core i e) t

def arrives : Move → Bool
  | .core _ e => e.2.1
  | .up => true
  | .down => false

def visited (w : List Move) := w.any arrives

theorem appendExec {P z s t w u d v k}
    (bound : Path z (Core P) u d s v k) (r : Exec P s w t) :
    Path z (Core P) (u+ups w) (d+downs w) t (v || visited w) (k+w.length) := by
  induction r generalizing u d v k with
  | nil => simpa [ups,downs,visited] using bound
  | @cons s mid t a w step rest ih =>
    cases step with
    | inner s i dest good =>
      have one := Path.inner bound (show Core P s (place s i dest) from ⟨i,_,.inner _ _ _ good⟩)
      simpa [ups,downs,visited,arrives,place,Bool.or_assoc,Nat.add_comm,Nat.add_left_comm,
        Nat.add_assoc] using ih one
    | up x =>
      simpa [ups,downs,visited,arrives,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        ih (.up bound)
    | down x =>
      obtain rfl : v=true := visits bound (.inr rfl)
      simpa [ups,downs,visited,arrives,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        ih (.down bound)

theorem path_of_exec {P z t w} (r : Exec P (false,z) w t) :
    Path z (Core P) (ups w) (downs w) t (visited w) w.length := by
  simpa using appendExec (Path.start (core:=Core P) (initial:=z)) r

theorem exec_of_path {P z t u d v k} (p : Path z (Core P) u d t v k) :
    ∃ w, Exec P (false,z) w t ∧ ups w=u ∧ downs w=d ∧ visited w=v ∧ w.length=k := by
  induction p with
  | start => exact ⟨[],.nil _,rfl,rfl,rfl,rfl⟩
  | @inner u d s t v k prev edge ih =>
    obtain ⟨w,r,up,down,vis,len⟩ := ih
    obtain ⟨i,e,single⟩ := edge
    have eq : arrives (.core i e)=t.1 := by cases single; rfl
    refine ⟨w++[.core i e],r.append (.cons single (.nil _)),?_,?_,?_,?_⟩
    · simpa [ups] using up
    · simpa [downs] using down
    · simp [visited] at vis ⊢; simp [vis,eq]
    · simp [len]
  | @up u d x v k prev ih =>
    obtain ⟨w,r,up,down,vis,len⟩ := ih
    exact ⟨w++[.up],r.append (.cons (.up _) (.nil _)),by simp [ups] at up ⊢; omega,
        by simpa [downs] using down,by simp [visited,arrives],by simp [len]⟩
  | @down u d x v k prev ih =>
    obtain ⟨w,r,up,down,vis,len⟩ := ih
    have seen : v=true := visits prev (.inr rfl)
    exact ⟨w++[.down],r.append (.cons (.down _) (.nil _)),by simpa [ups] using up,
        by simp [downs] at down ⊢; omega,by simpa [visited,arrives,seen] using vis.trans seen,
        by simp [len]⟩

def boundedSupport (P : Program) (z : I → Bool) (s : Config) (u d : Nat) (v : Bool) (k : Nat) :=
  ∃ w, Exec P (false,z) w s ∧ ups w=u ∧ downs w=d ∧ (v=true → visited w=true) ∧ w.length≤k

theorem fold_bound (u d) : (fold 5 u d).1≤9 ∧ (fold 5 u d).2≤9 := by
  simp only [fold,clip]; split_ifs <;> omega

/-- If both counters are positive in total, the number of workers pays for the
representative path. At zero counts a compulsory visit may be paid for by the
single neutral worker which requires that visit. -/
def limit (u d : Nat) (v : Bool) := if u+d=0 ∧ v=true then 13 else cap u d

theorem shrink {P z} (finiteClose : ∀ m≤3, ∀ h≤7,
    ArcClosure z (Core P) (m+h) m ∧ ArcClosure z (Core P) m (m+h))
    (finiteSize : ∀ u≤9, ∀ d≤9, ∀ t v, Support z (Core P) u d t v →
      boundedSupport P z t u d v (limit u d v))
    {s w v} (r : Exec P (false,z) w s) (hv : v=true → visited w=true) :
    boundedSupport P z s (ups w) (downs w) v (limit (ups w) (downs w) v) := by
  let u := ups w
  let d := downs w
  have lifted := project finiteClose (path_of_exec r)
  obtain ⟨seen,k,path,visitedOK⟩ := lifted
  have reach : Tag z (Core P) u d s v := ⟨seen,k,path,visitedOK ∘ hv⟩
  obtain ⟨a,b⟩ := fold_bound u d
  obtain ⟨q,qr,qu,qd,qv,ql⟩ := finiteSize _ a _ b s v reach
  change boundedSupport P z s u d v (limit u d v)
  by_cases h : u+d=0
  · have U : u=0 := by omega
    have D : d=0 := by omega
    rw [U,D] at qu qd ql ⊢
    exact ⟨q,qr,qu,qd,qv,ql⟩
  · have pos := folded_pos (Nat.pos_of_ne_zero h)
    have atFold : ¬ ((fold 5 u d).1+(fold 5 u d).2=0 ∧ v=true) := fun k => (Nat.ne_of_gt pos) k.1
    have atActual : ¬ (u+d=0 ∧ v=true) := fun k => h k.1
    have bounded : Short P (false,z) s (fold 5 u d).1 (fold 5 u d).2 := by
      exact ⟨q,qr,qu,qd,by simpa only [limit,if_neg atFold] using ql⟩
    obtain ⟨q',r',u',d',len⟩ := from_finite bounded
    have req : visited q'=true := visits (path_of_exec r') (.inl (by omega))
    exact ⟨q',r',u',d',fun _ => req,by simpa only [limit,if_neg atActual] using len⟩

#print axioms shrink
end MalkisAnchor
