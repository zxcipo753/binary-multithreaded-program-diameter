import PoolReduction
namespace MalkisRootIdentities
open MalkisPackets MalkisCounters MalkisPositiveGrid MalkisGrid MalkisData
def isConsistent (i : Nat) : Bool :=
  let u := i/320
  let d := i/32%10
  let s := i/2%16
  let v := i%2
  let p := fold 5 u d
  root u d s v == root p.1 p.2 s v &&
    (decide (u+d=0 ∧ s%2=0) || root u d s v == root u d s 0)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
private theorem b0 : MalkisRefs.Segment isConsistent 0 100 := MalkisRefs.interval _ _ (by decide)
private theorem b100 : MalkisRefs.Segment isConsistent 100 100 := MalkisRefs.interval _ _ (by decide)
private theorem b200 : MalkisRefs.Segment isConsistent 200 100 := MalkisRefs.interval _ _ (by decide)
private theorem b300 : MalkisRefs.Segment isConsistent 300 100 := MalkisRefs.interval _ _ (by decide)
private theorem b400 : MalkisRefs.Segment isConsistent 400 100 := MalkisRefs.interval _ _ (by decide)
private theorem b500 : MalkisRefs.Segment isConsistent 500 100 := MalkisRefs.interval _ _ (by decide)
private theorem b600 : MalkisRefs.Segment isConsistent 600 100 := MalkisRefs.interval _ _ (by decide)
private theorem b700 : MalkisRefs.Segment isConsistent 700 100 := MalkisRefs.interval _ _ (by decide)
private theorem b800 : MalkisRefs.Segment isConsistent 800 100 := MalkisRefs.interval _ _ (by decide)
private theorem b900 : MalkisRefs.Segment isConsistent 900 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1000 : MalkisRefs.Segment isConsistent 1000 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1100 : MalkisRefs.Segment isConsistent 1100 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1200 : MalkisRefs.Segment isConsistent 1200 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1300 : MalkisRefs.Segment isConsistent 1300 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1400 : MalkisRefs.Segment isConsistent 1400 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1500 : MalkisRefs.Segment isConsistent 1500 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1600 : MalkisRefs.Segment isConsistent 1600 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1700 : MalkisRefs.Segment isConsistent 1700 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1800 : MalkisRefs.Segment isConsistent 1800 100 := MalkisRefs.interval _ _ (by decide)
private theorem b1900 : MalkisRefs.Segment isConsistent 1900 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2000 : MalkisRefs.Segment isConsistent 2000 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2100 : MalkisRefs.Segment isConsistent 2100 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2200 : MalkisRefs.Segment isConsistent 2200 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2300 : MalkisRefs.Segment isConsistent 2300 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2400 : MalkisRefs.Segment isConsistent 2400 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2500 : MalkisRefs.Segment isConsistent 2500 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2600 : MalkisRefs.Segment isConsistent 2600 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2700 : MalkisRefs.Segment isConsistent 2700 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2800 : MalkisRefs.Segment isConsistent 2800 100 := MalkisRefs.interval _ _ (by decide)
private theorem b2900 : MalkisRefs.Segment isConsistent 2900 100 := MalkisRefs.interval _ _ (by decide)
private theorem b3000 : MalkisRefs.Segment isConsistent 3000 100 := MalkisRefs.interval _ _ (by decide)
private theorem b3100 : MalkisRefs.Segment isConsistent 3100 100 := MalkisRefs.interval _ _ (by decide)
theorem checked (i : Nat) (hi : i<3200) : isConsistent i=true := by
  by_cases h16 : i<1600
  ·
    by_cases h8 : i<800
    ·
      by_cases h4 : i<400
      ·
        by_cases h2 : i<200
        ·
          by_cases h1 : i<100
          ·
            exact b0 i (by omega) (by omega)
          ·
            exact b100 i (by omega) (by omega)
        ·
          by_cases h3 : i<300
          ·
            exact b200 i (by omega) (by omega)
          ·
            exact b300 i (by omega) (by omega)
      ·
        by_cases h6 : i<600
        ·
          by_cases h5 : i<500
          ·
            exact b400 i (by omega) (by omega)
          ·
            exact b500 i (by omega) (by omega)
        ·
          by_cases h7 : i<700
          ·
            exact b600 i (by omega) (by omega)
          ·
            exact b700 i (by omega) (by omega)
    ·
      by_cases h12 : i<1200
      ·
        by_cases h10 : i<1000
        ·
          by_cases h9 : i<900
          ·
            exact b800 i (by omega) (by omega)
          ·
            exact b900 i (by omega) (by omega)
        ·
          by_cases h11 : i<1100
          ·
            exact b1000 i (by omega) (by omega)
          ·
            exact b1100 i (by omega) (by omega)
      ·
        by_cases h14 : i<1400
        ·
          by_cases h13 : i<1300
          ·
            exact b1200 i (by omega) (by omega)
          ·
            exact b1300 i (by omega) (by omega)
        ·
          by_cases h15 : i<1500
          ·
            exact b1400 i (by omega) (by omega)
          ·
            exact b1500 i (by omega) (by omega)
  ·
    by_cases h24 : i<2400
    ·
      by_cases h20 : i<2000
      ·
        by_cases h18 : i<1800
        ·
          by_cases h17 : i<1700
          ·
            exact b1600 i (by omega) (by omega)
          ·
            exact b1700 i (by omega) (by omega)
        ·
          by_cases h19 : i<1900
          ·
            exact b1800 i (by omega) (by omega)
          ·
            exact b1900 i (by omega) (by omega)
      ·
        by_cases h22 : i<2200
        ·
          by_cases h21 : i<2100
          ·
            exact b2000 i (by omega) (by omega)
          ·
            exact b2100 i (by omega) (by omega)
        ·
          by_cases h23 : i<2300
          ·
            exact b2200 i (by omega) (by omega)
          ·
            exact b2300 i (by omega) (by omega)
    ·
      by_cases h28 : i<2800
      ·
        by_cases h26 : i<2600
        ·
          by_cases h25 : i<2500
          ·
            exact b2400 i (by omega) (by omega)
          ·
            exact b2500 i (by omega) (by omega)
        ·
          by_cases h27 : i<2700
          ·
            exact b2600 i (by omega) (by omega)
          ·
            exact b2700 i (by omega) (by omega)
      ·
        by_cases h30 : i<3000
        ·
          by_cases h29 : i<2900
          ·
            exact b2800 i (by omega) (by omega)
          ·
            exact b2900 i (by omega) (by omega)
        ·
          by_cases h31 : i<3100
          ·
            exact b3000 i (by omega) (by omega)
          ·
            exact b3100 i (by omega) (by omega)
theorem atCell (u d s v : Nat) (hu : u<10) (hd : d<10) (hs : s<16) (hv : v<2) :
    root u d s v=root (fold 5 u d).1 (fold 5 u d).2 s v ∧
      ((u+d=0 ∧ s%2=0) ∨ root u d s v=root u d s 0) := by
  let i := 320*u+32*d+2*s+v
  have h := checked i (by dsimp [i]; omega)
  have a : i/320=u := by dsimp [i]; omega
  have b : i/32%10=d := by dsimp [i]; omega
  have c : i/2%16=s := by dsimp [i]; omega
  have e : i%2=v := by dsimp [i]; omega
  simpa only [isConsistent,a,b,c,e,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using h

theorem stateSize (s : MalkisTrace.Config) : stateIndex s<16 := by
  unfold stateIndex localIndex
  cases s.2 0 <;> cases s.2 1 <;> cases s.2 2 <;> cases s.1 <;> decide

theorem foldPositive (P u d s v) (hu : u≤9) (hd : d≤9) :
    positive P (u,d) s v ↔ positive P (fold 5 u d) s v := by
  have lim : Bool.toNat v<2 := by cases v <;> decide
  have eq := (atCell u d (stateIndex s) v.toNat (by omega) (by omega) (stateSize s) lim).1
  exact Iff.of_eq (congrArg (fun r => MalkisLanes.satisfies (MalkisEncoding.mask P) (family 36 r)=true) eq)

theorem markPositive (P u d s v) (hu : u≤9) (hd : d≤9) (automatic : 0<u+d ∨ s.1=true) :
    positive P (u,d) s v ↔ positive P (u,d) s false := by
  have lim : Bool.toNat v<2 := by cases v <;> decide
  have eq := (atCell u d (stateIndex s) v.toNat (by omega) (by omega) (stateSize s) lim).2
  rcases eq with h|eq
  · exfalso
    rcases automatic with pos|yes
    · omega
    · have odd : (stateIndex s)%2=1 := by unfold stateIndex; rw [yes]; simp [Bool.toNat_true]
      omega
  · exact Iff.of_eq (congrArg (fun r => MalkisLanes.satisfies (MalkisEncoding.mask P) (family 36 r)=true) eq)

#print axioms markPositive
#print axioms foldPositive
end MalkisRootIdentities
