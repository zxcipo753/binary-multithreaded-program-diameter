import PlaneSemantics
namespace MalkisPlanes
open MalkisPackets MalkisPool MalkisData
def checkIndex (i : Nat) := matchBlock (i%36) (i/36)
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
private theorem block0 : MalkisRefs.Segment checkIndex 0 475 := MalkisRefs.interval _ _ (by decide)
private theorem block1 : MalkisRefs.Segment checkIndex 475 475 := MalkisRefs.interval _ _ (by decide)
private theorem block2 : MalkisRefs.Segment checkIndex 950 475 := MalkisRefs.interval _ _ (by decide)
private theorem block3 : MalkisRefs.Segment checkIndex 1425 475 := MalkisRefs.interval _ _ (by decide)
private theorem block4 : MalkisRefs.Segment checkIndex 1900 475 := MalkisRefs.interval _ _ (by decide)
private theorem block5 : MalkisRefs.Segment checkIndex 2375 475 := MalkisRefs.interval _ _ (by decide)
private theorem block6 : MalkisRefs.Segment checkIndex 2850 475 := MalkisRefs.interval _ _ (by decide)
private theorem block7 : MalkisRefs.Segment checkIndex 3325 475 := MalkisRefs.interval _ _ (by decide)
private theorem block8 : MalkisRefs.Segment checkIndex 3800 475 := MalkisRefs.interval _ _ (by decide)
private theorem block9 : MalkisRefs.Segment checkIndex 4275 475 := MalkisRefs.interval _ _ (by decide)
private theorem block10 : MalkisRefs.Segment checkIndex 4750 475 := MalkisRefs.interval _ _ (by decide)
private theorem block11 : MalkisRefs.Segment checkIndex 5225 475 := MalkisRefs.interval _ _ (by decide)
private theorem block12 : MalkisRefs.Segment checkIndex 5700 475 := MalkisRefs.interval _ _ (by decide)
private theorem block13 : MalkisRefs.Segment checkIndex 6175 475 := MalkisRefs.interval _ _ (by decide)
private theorem block14 : MalkisRefs.Segment checkIndex 6650 475 := MalkisRefs.interval _ _ (by decide)
private theorem block15 : MalkisRefs.Segment checkIndex 7125 475 := MalkisRefs.interval _ _ (by decide)
private theorem block16 : MalkisRefs.Segment checkIndex 7600 475 := MalkisRefs.interval _ _ (by decide)
private theorem block17 : MalkisRefs.Segment checkIndex 8075 475 := MalkisRefs.interval _ _ (by decide)
private theorem block18 : MalkisRefs.Segment checkIndex 8550 475 := MalkisRefs.interval _ _ (by decide)
private theorem block19 : MalkisRefs.Segment checkIndex 9025 475 := MalkisRefs.interval _ _ (by decide)
private theorem block20 : MalkisRefs.Segment checkIndex 9500 475 := MalkisRefs.interval _ _ (by decide)
private theorem block21 : MalkisRefs.Segment checkIndex 9975 475 := MalkisRefs.interval _ _ (by decide)
private theorem block22 : MalkisRefs.Segment checkIndex 10450 475 := MalkisRefs.interval _ _ (by decide)
private theorem block23 : MalkisRefs.Segment checkIndex 10925 475 := MalkisRefs.interval _ _ (by decide)
private theorem block24 : MalkisRefs.Segment checkIndex 11400 475 := MalkisRefs.interval _ _ (by decide)
private theorem block25 : MalkisRefs.Segment checkIndex 11875 475 := MalkisRefs.interval _ _ (by decide)
private theorem block26 : MalkisRefs.Segment checkIndex 12350 475 := MalkisRefs.interval _ _ (by decide)
private theorem block27 : MalkisRefs.Segment checkIndex 12825 475 := MalkisRefs.interval _ _ (by decide)
private theorem block28 : MalkisRefs.Segment checkIndex 13300 475 := MalkisRefs.interval _ _ (by decide)
private theorem block29 : MalkisRefs.Segment checkIndex 13775 475 := MalkisRefs.interval _ _ (by decide)
private theorem block30 : MalkisRefs.Segment checkIndex 14250 475 := MalkisRefs.interval _ _ (by decide)
private theorem block31 : MalkisRefs.Segment checkIndex 14725 475 := MalkisRefs.interval _ _ (by decide)
private theorem block32 : MalkisRefs.Segment checkIndex 15200 475 := MalkisRefs.interval _ _ (by decide)
private theorem block33 : MalkisRefs.Segment checkIndex 15675 475 := MalkisRefs.interval _ _ (by decide)
private theorem block34 : MalkisRefs.Segment checkIndex 16150 475 := MalkisRefs.interval _ _ (by decide)
private theorem block35 : MalkisRefs.Segment checkIndex 16625 475 := MalkisRefs.interval _ _ (by decide)
private theorem checked (i : Nat) (hi : i<17100) : checkIndex i=true := by
  by_cases h18 : i < 8550
  ·
    by_cases h9 : i < 4275
    ·
      by_cases h4 : i < 1900
      ·
        by_cases h2 : i < 950
        ·
          by_cases h1 : i < 475
          ·
            exact block0 i (by omega) (by omega)
          ·
            exact block1 i (by omega) (by omega)
        ·
          by_cases h3 : i < 1425
          ·
            exact block2 i (by omega) (by omega)
          ·
            exact block3 i (by omega) (by omega)
      ·
        by_cases h6 : i < 2850
        ·
          by_cases h5 : i < 2375
          ·
            exact block4 i (by omega) (by omega)
          ·
            exact block5 i (by omega) (by omega)
        ·
          by_cases h7 : i < 3325
          ·
            exact block6 i (by omega) (by omega)
          ·
            by_cases h8 : i < 3800
            ·
              exact block7 i (by omega) (by omega)
            ·
              exact block8 i (by omega) (by omega)
    ·
      by_cases h13 : i < 6175
      ·
        by_cases h11 : i < 5225
        ·
          by_cases h10 : i < 4750
          ·
            exact block9 i (by omega) (by omega)
          ·
            exact block10 i (by omega) (by omega)
        ·
          by_cases h12 : i < 5700
          ·
            exact block11 i (by omega) (by omega)
          ·
            exact block12 i (by omega) (by omega)
      ·
        by_cases h15 : i < 7125
        ·
          by_cases h14 : i < 6650
          ·
            exact block13 i (by omega) (by omega)
          ·
            exact block14 i (by omega) (by omega)
        ·
          by_cases h16 : i < 7600
          ·
            exact block15 i (by omega) (by omega)
          ·
            by_cases h17 : i < 8075
            ·
              exact block16 i (by omega) (by omega)
            ·
              exact block17 i (by omega) (by omega)
  ·
    by_cases h27 : i < 12825
    ·
      by_cases h22 : i < 10450
      ·
        by_cases h20 : i < 9500
        ·
          by_cases h19 : i < 9025
          ·
            exact block18 i (by omega) (by omega)
          ·
            exact block19 i (by omega) (by omega)
        ·
          by_cases h21 : i < 9975
          ·
            exact block20 i (by omega) (by omega)
          ·
            exact block21 i (by omega) (by omega)
      ·
        by_cases h24 : i < 11400
        ·
          by_cases h23 : i < 10925
          ·
            exact block22 i (by omega) (by omega)
          ·
            exact block23 i (by omega) (by omega)
        ·
          by_cases h25 : i < 11875
          ·
            exact block24 i (by omega) (by omega)
          ·
            by_cases h26 : i < 12350
            ·
              exact block25 i (by omega) (by omega)
            ·
              exact block26 i (by omega) (by omega)
    ·
      by_cases h31 : i < 14725
      ·
        by_cases h29 : i < 13775
        ·
          by_cases h28 : i < 13300
          ·
            exact block27 i (by omega) (by omega)
          ·
            exact block28 i (by omega) (by omega)
        ·
          by_cases h30 : i < 14250
          ·
            exact block29 i (by omega) (by omega)
          ·
            exact block30 i (by omega) (by omega)
      ·
        by_cases h33 : i < 15675
        ·
          by_cases h32 : i < 15200
          ·
            exact block31 i (by omega) (by omega)
          ·
            exact block32 i (by omega) (by omega)
        ·
          by_cases h34 : i < 16150
          ·
            exact block33 i (by omega) (by omega)
          ·
            by_cases h35 : i < 16625
            ·
              exact block34 i (by omega) (by omega)
            ·
              exact block35 i (by omega) (by omega)
theorem column (k j : Nat) (hj : j<nPrograms) : (baseVal k).testBit j=(programAt j).testBit k := by
  change j < 15200 at hj
  by_cases hk : k<36
  · let a := j/32
    have ha : a<475 := by dsimp [a]; omega
    have small : 36*a+k<17100 := by omega
    have h := checked (36*a+k) small
    have q : (36*a+k)/36=a := by omega
    have r : (36*a+k)%36=k := by omega
    simp only [checkIndex,q,r] at h
    have eq := oneBlock h hk (j%32) (by omega)
    rwa [show 32*a+j%32=j by dsimp [a]; omega] at eq
  · have size : planes.size=36 := by decide
    have none := @Array.getElem?_eq_none Nat k planes (by omega)
    have small : programAt j < 2^36 := (MalkisPoolReduction.atMask j).isLt
    have bound : programAt j < 2^k := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    simp [baseVal,none,Nat.testBit_lt_two_pow bound]

theorem base_lane (j : Nat) (hj : j<nPrograms) (r : Nat) :
    (run baseVal r).testBit j=MalkisLanes.satisfies (programAt j) (MalkisPositiveGrid.family 36 r) :=
  MalkisPositiveGrid.lane _ j hj baseVal (fun k => column k j hj) r

#print axioms base_lane
end MalkisPlanes
