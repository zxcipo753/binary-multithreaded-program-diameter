import RuleMasks

namespace MalkisTapes
open MalkisTrace MalkisFlux MalkisAnchor MalkisMeaning MalkisMasks MalkisEncoding MalkisGrid

abbrev Small := Fin 16
def cfg (s : Small) : Config := (s.val.testBit 0, fun i => s.val.testBit (i.val+1))
def packState (s : Config) : Small := Fin.ofNat 16 (stateIndex s)

private theorem cfg_pack : ∀ s : Config, cfg (packState s)=s := by decide

def actor (a : Small) : I := Fin.ofNat 3 (a.val/4)
def dest (a : Small) : State := (a.val.testBit 0,a.val.testBit 1)
def edge (s a : Small) : Edge := (entry (cfg s) (actor a),dest a)
def move (s a : Small) := if a.val=12 then Move.up else if a.val=13 then Move.down else
  Move.core (actor a) (edge s a)

def next (s a : Small) : Small :=
  if a.val=12 then packState (true,(cfg s).2) else if a.val=13 then packState (false,(cfg s).2)
  else packState (place (cfg s) (actor a) (dest a))

def legal (p : Nat) (s a : Small) :=
  if a.val=12 then !(cfg s).1 else if a.val=13 then (cfg s).1 else
  decide (a.val < 12 ∧ (edge s a).1≠(edge s a).2) && p.testBit (idx (actor a) (edge s a))

theorem step {p : Mask} {s a : Small} (yes : legal p s a=true) :
    Legal (rules p) (cfg s) (move s a) (cfg (next s a)) := by
  by_cases u : a.val=12
  · have src : (cfg s).1=false := by simpa [legal,u] using yes
    have first := Legal.up (P:=rules p) (cfg s).2
    simp only [move,next,if_pos u,cfg_pack]
    rwa [← show cfg s=(false,(cfg s).2) from Prod.ext src rfl] at first
  · by_cases d : a.val=13
    · have src : (cfg s).1=true := by simpa [legal,u,d] using yes
      have first := Legal.down (P:=rules p) (cfg s).2
      simp only [move,next,if_neg u,if_pos d,cfg_pack]
      rwa [← show cfg s=(true,(cfg s).2) from Prod.ext src rfl] at first
    · simp only [legal,if_neg u,if_neg d,Bool.and_eq_true,decide_eq_true_eq] at yes
      simpa only [move,next,if_neg u,if_neg d,cfg_pack,edge] using
        Legal.inner (P:=rules p) (cfg s) (actor a) (dest a) ⟨yes.1.2,yes.2⟩

def du (a : Small) := if a.val=12 then 1 else 0
def dd (a : Small) := if a.val=13 then 1 else 0

theorem up_count (s a : Small) (w : List Move) : ups (move s a::w)=ups w+du a := by
  by_cases u : a.val=12 <;> by_cases d : a.val=13 <;> simp_all [ups,move,du]
theorem down_count (s a : Small) (w : List Move) : downs (move s a::w)=downs w+dd a := by
  by_cases u : a.val=12 <;> by_cases d : a.val=13 <;> simp_all [downs,move,dd]
theorem arrives_eq (s a : Small) : arrives (move s a)=(cfg (next s a)).1 := by
  by_cases u : a.val=12 <;> by_cases d : a.val=13 <;>
    simp_all [move,next,cfg_pack,arrives,edge,place]

/-- Low nibbles of a packed tape are executed first. Checking both the
stated length and the absence of unused high digits makes the format exact. -/
def accepts (p : Nat) (target : Small) : Nat → Small → Nat → Nat → Nat → Bool → Bool
  | 0,s,tape,u,d,v => decide (s=target ∧ tape=0 ∧ u=0 ∧ d=0 ∧ v=false)
  | k+1,s,tape,u,d,v =>
    let a := Fin.ofNat 16 tape
    let t := next s a
    legal p s a && decide (du a ≤ u ∧ dd a ≤ d) &&
      accepts p target k t (tape/16) (u-du a) (d-dd a) (v && !(cfg t).1)

theorem sound {p : Mask} {target : Small} {k s tape u d v}
    (ok : accepts p target k s tape u d v=true) :
    ∃ w, Exec (rules p) (cfg s) w (cfg target) ∧ w.length=k ∧
      ups w=u ∧ downs w=d ∧ (v=true → visited w=true) := by
  induction k generalizing s tape u d v with
  | zero =>
    obtain ⟨rfl,_,rfl,rfl,rfl⟩ := of_decide_eq_true ok
    exact ⟨[],.nil _,rfl,rfl,rfl,by simp⟩
  | succ k ih =>
    let a := Fin.ofNat 16 tape
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨pass,bud⟩,tail⟩ := ok
    have budget : du a ≤ u ∧ dd a ≤ d := bud
    obtain ⟨w,r,len,up,down,req⟩ := ih tail
    refine ⟨move s a::w,.cons (step pass) r,by simp [len],?_,?_,?_⟩
    · rw [up_count,up]; exact Nat.sub_add_cancel budget.1
    · rw [down_count,down]; exact Nat.sub_add_cancel budget.2
    · intro hv
      unfold visited
      simp only [List.any_cons,arrives_eq,Bool.or_eq_true]
      by_cases b : (cfg (next s a)).1=true
      · exact .inl b
      · exact .inr (req (by simpa [a,hv] using Bool.eq_false_iff.mpr b))

theorem witness {p : Mask} {target : Small} {k tape u d v}
    (ok : accepts p target k 0 tape u d v=true) (len : k ≤ limit u d v) :
    boundedSupport (rules p) initial (cfg target) u d v (limit u d v) := by
  obtain ⟨w,r,l,a,b,req⟩ := sound ok
  have z : cfg 0=(false,initial) := by decide
  exact ⟨w,z ▸ r,a,b,req,l.trans_le len⟩

#print axioms witness
end MalkisTapes
