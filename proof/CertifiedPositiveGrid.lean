import PositiveEvaluation
import CertifiedPool
import LaneImplications
namespace MalkisPositiveEval
open MalkisPackets MalkisData MalkisPool MalkisPoolReduction MalkisPositiveGrid
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
private theorem batch0 : MalkisRefs.Segment validAt 0 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch256 : MalkisRefs.Segment validAt 256 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch512 : MalkisRefs.Segment validAt 512 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch768 : MalkisRefs.Segment validAt 768 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch1024 : MalkisRefs.Segment validAt 1024 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch1280 : MalkisRefs.Segment validAt 1280 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch1536 : MalkisRefs.Segment validAt 1536 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch1792 : MalkisRefs.Segment validAt 1792 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch2048 : MalkisRefs.Segment validAt 2048 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch2304 : MalkisRefs.Segment validAt 2304 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch2560 : MalkisRefs.Segment validAt 2560 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch2816 : MalkisRefs.Segment validAt 2816 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch3072 : MalkisRefs.Segment validAt 3072 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch3328 : MalkisRefs.Segment validAt 3328 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch3584 : MalkisRefs.Segment validAt 3584 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch3840 : MalkisRefs.Segment validAt 3840 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch4096 : MalkisRefs.Segment validAt 4096 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch4352 : MalkisRefs.Segment validAt 4352 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch4608 : MalkisRefs.Segment validAt 4608 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch4864 : MalkisRefs.Segment validAt 4864 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch5120 : MalkisRefs.Segment validAt 5120 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch5376 : MalkisRefs.Segment validAt 5376 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch5632 : MalkisRefs.Segment validAt 5632 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch5888 : MalkisRefs.Segment validAt 5888 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch6144 : MalkisRefs.Segment validAt 6144 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch6400 : MalkisRefs.Segment validAt 6400 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch6656 : MalkisRefs.Segment validAt 6656 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch6912 : MalkisRefs.Segment validAt 6912 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch7168 : MalkisRefs.Segment validAt 7168 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch7424 : MalkisRefs.Segment validAt 7424 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch7680 : MalkisRefs.Segment validAt 7680 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch7936 : MalkisRefs.Segment validAt 7936 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch8192 : MalkisRefs.Segment validAt 8192 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch8448 : MalkisRefs.Segment validAt 8448 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch8704 : MalkisRefs.Segment validAt 8704 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch8960 : MalkisRefs.Segment validAt 8960 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch9216 : MalkisRefs.Segment validAt 9216 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch9472 : MalkisRefs.Segment validAt 9472 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch9728 : MalkisRefs.Segment validAt 9728 256 := MalkisRefs.interval _ _ (by decide)
private theorem batch9984 : MalkisRefs.Segment validAt 9984 163 := MalkisRefs.interval _ _ (by decide)
theorem gatesValid (i : Nat) (hi : i<nNodes) : validAt i=true := by
  change i<10147 at hi
  by_cases h20 : i<5120
  ·
    by_cases h10 : i<2560
    ·
      by_cases h5 : i<1280
      ·
        by_cases h2 : i<512
        ·
          by_cases h1 : i<256
          ·
            exact batch0 i (by omega) (by omega)
          ·
            exact batch256 i (by omega) (by omega)
        ·
          by_cases h3 : i<768
          ·
            exact batch512 i (by omega) (by omega)
          ·
            by_cases h4 : i<1024
            ·
              exact batch768 i (by omega) (by omega)
            ·
              exact batch1024 i (by omega) (by omega)
      ·
        by_cases h7 : i<1792
        ·
          by_cases h6 : i<1536
          ·
            exact batch1280 i (by omega) (by omega)
          ·
            exact batch1536 i (by omega) (by omega)
        ·
          by_cases h8 : i<2048
          ·
            exact batch1792 i (by omega) (by omega)
          ·
            by_cases h9 : i<2304
            ·
              exact batch2048 i (by omega) (by omega)
            ·
              exact batch2304 i (by omega) (by omega)
    ·
      by_cases h15 : i<3840
      ·
        by_cases h12 : i<3072
        ·
          by_cases h11 : i<2816
          ·
            exact batch2560 i (by omega) (by omega)
          ·
            exact batch2816 i (by omega) (by omega)
        ·
          by_cases h13 : i<3328
          ·
            exact batch3072 i (by omega) (by omega)
          ·
            by_cases h14 : i<3584
            ·
              exact batch3328 i (by omega) (by omega)
            ·
              exact batch3584 i (by omega) (by omega)
      ·
        by_cases h17 : i<4352
        ·
          by_cases h16 : i<4096
          ·
            exact batch3840 i (by omega) (by omega)
          ·
            exact batch4096 i (by omega) (by omega)
        ·
          by_cases h18 : i<4608
          ·
            exact batch4352 i (by omega) (by omega)
          ·
            by_cases h19 : i<4864
            ·
              exact batch4608 i (by omega) (by omega)
            ·
              exact batch4864 i (by omega) (by omega)
  ·
    by_cases h30 : i<7680
    ·
      by_cases h25 : i<6400
      ·
        by_cases h22 : i<5632
        ·
          by_cases h21 : i<5376
          ·
            exact batch5120 i (by omega) (by omega)
          ·
            exact batch5376 i (by omega) (by omega)
        ·
          by_cases h23 : i<5888
          ·
            exact batch5632 i (by omega) (by omega)
          ·
            by_cases h24 : i<6144
            ·
              exact batch5888 i (by omega) (by omega)
            ·
              exact batch6144 i (by omega) (by omega)
      ·
        by_cases h27 : i<6912
        ·
          by_cases h26 : i<6656
          ·
            exact batch6400 i (by omega) (by omega)
          ·
            exact batch6656 i (by omega) (by omega)
        ·
          by_cases h28 : i<7168
          ·
            exact batch6912 i (by omega) (by omega)
          ·
            by_cases h29 : i<7424
            ·
              exact batch7168 i (by omega) (by omega)
            ·
              exact batch7424 i (by omega) (by omega)
    ·
      by_cases h35 : i<8960
      ·
        by_cases h32 : i<8192
        ·
          by_cases h31 : i<7936
          ·
            exact batch7680 i (by omega) (by omega)
          ·
            exact batch7936 i (by omega) (by omega)
        ·
          by_cases h33 : i<8448
          ·
            exact batch8192 i (by omega) (by omega)
          ·
            by_cases h34 : i<8704
            ·
              exact batch8448 i (by omega) (by omega)
            ·
              exact batch8704 i (by omega) (by omega)
      ·
        by_cases h37 : i<9472
        ·
          by_cases h36 : i<9216
          ·
            exact batch8960 i (by omega) (by omega)
          ·
            exact batch9216 i (by omega) (by omega)
        ·
          by_cases h38 : i<9728
          ·
            exact batch9472 i (by omega) (by omega)
          ·
            by_cases h39 : i<9984
            ·
              exact batch9728 i (by omega) (by omega)
            ·
              exact batch9984 i (by omega) (by omega)
theorem exact_table (v : Nat → Nat) {r : Nat} (hr : r<nNodes+2) :
    (table v)[r]?.getD 0 = run v r := table_eq_run gatesValid v hr

theorem storedLane {j r : Nat} (hj : j<nPrograms) (hr : r<nNodes+2) :
    ((table baseVal)[r]?.getD 0).testBit j=MalkisLanes.satisfies (programAt j) (family 36 r) := by
  rw [exact_table _ hr]
  exact MalkisPlanes.base_lane j hj r

theorem forcedLane {j r : Nat} (hj : j<nPrograms) (hr : r<nNodes+2) (k : Option Nat) :
    ((table (MalkisLaneImp.forcePlanes k))[r]?.getD 0).testBit j =
      MalkisLanes.satisfies (MalkisLaneImp.forceMask (programAt j) k) (family 36 r) := by
  rw [exact_table _ hr]
  exact lane _ j hj _ (MalkisLaneImp.forced_bits hj (fun i => MalkisPlanes.column i j hj) k) r

theorem controllerClosure (bits : MalkisLaneImp.CoreBits) (P : MalkisTrace.Program)
    (u d : Nat) (hu : u≤9) (hd : d≤9) {s t v} (edge : MalkisAnchor.Core P s t)
    (before : positive P (u,d) s v) : positive P (u,d) t (v || t.1) :=
  MalkisLaneImp.core MalkisRootCover.covered (fun j hj i => MalkisPlanes.column i j hj)
    bits P u d hu hd edge before

theorem replacement {P u d v l e f}
    (tested : ∀ j < nPrograms, MalkisReplace.obligation positive
      (MalkisMasks.rules (atMask j)) u d v l e f) :
    MalkisReplace.obligation positive P u d v l e f :=
  MalkisPoolReduction.repair MalkisRootCover.covered tested

#print axioms storedLane
#print axioms forcedLane
#print axioms controllerClosure
#print axioms replacement
end MalkisPositiveEval
