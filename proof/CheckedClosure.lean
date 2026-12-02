import BDDClosure
namespace MalkisInclusion
open MalkisBDDData

def Segment (test : Nat → Bool) (a n : Nat) := ∀ i, a ≤ i → i<a+n → test i=true

theorem interval {test : Nat → Bool} (a n : Nat)
    (checked : (List.range n).all (fun i => test (a+i))=true) : Segment test a n := by
  intro i low high
  have b : i-a∈List.range n := List.mem_range.mpr (by omega)
  have ok := (List.all_eq_true.mp checked) (i-a) b
  simpa only [Nat.add_sub_of_le low] using ok

theorem merge {test a m n} (left : Segment test a m) (right : Segment test (a+m) n) :
    Segment test a (m+n) := by
  intro i h k
  by_cases lo : i<a+m
  · exact left i h lo
  · exact right i (by omega) (by omega)

def request (i : Nat) := obligations (i/240) ((i/16)%15) (i%16)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row0 : Segment rowTest 0 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row64 : Segment rowTest 64 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row128 : Segment rowTest 128 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row192 : Segment rowTest 192 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row256 : Segment rowTest 256 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row320 : Segment rowTest 320 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row384 : Segment rowTest 384 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row448 : Segment rowTest 448 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row512 : Segment rowTest 512 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row576 : Segment rowTest 576 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row640 : Segment rowTest 640 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row704 : Segment rowTest 704 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row768 : Segment rowTest 768 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row832 : Segment rowTest 832 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row896 : Segment rowTest 896 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row960 : Segment rowTest 960 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1024 : Segment rowTest 1024 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1088 : Segment rowTest 1088 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1152 : Segment rowTest 1152 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1216 : Segment rowTest 1216 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1280 : Segment rowTest 1280 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1344 : Segment rowTest 1344 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1408 : Segment rowTest 1408 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1472 : Segment rowTest 1472 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1536 : Segment rowTest 1536 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1600 : Segment rowTest 1600 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1664 : Segment rowTest 1664 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1728 : Segment rowTest 1728 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1792 : Segment rowTest 1792 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1856 : Segment rowTest 1856 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1920 : Segment rowTest 1920 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row1984 : Segment rowTest 1984 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2048 : Segment rowTest 2048 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2112 : Segment rowTest 2112 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2176 : Segment rowTest 2176 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2240 : Segment rowTest 2240 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2304 : Segment rowTest 2304 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2368 : Segment rowTest 2368 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2432 : Segment rowTest 2432 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2496 : Segment rowTest 2496 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2560 : Segment rowTest 2560 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2624 : Segment rowTest 2624 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2688 : Segment rowTest 2688 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2752 : Segment rowTest 2752 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2816 : Segment rowTest 2816 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2880 : Segment rowTest 2880 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row2944 : Segment rowTest 2944 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3008 : Segment rowTest 3008 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3072 : Segment rowTest 3072 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3136 : Segment rowTest 3136 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3200 : Segment rowTest 3200 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3264 : Segment rowTest 3264 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3328 : Segment rowTest 3328 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3392 : Segment rowTest 3392 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3456 : Segment rowTest 3456 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3520 : Segment rowTest 3520 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3584 : Segment rowTest 3584 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3648 : Segment rowTest 3648 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3712 : Segment rowTest 3712 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3776 : Segment rowTest 3776 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3840 : Segment rowTest 3840 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3904 : Segment rowTest 3904 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row3968 : Segment rowTest 3968 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4032 : Segment rowTest 4032 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4096 : Segment rowTest 4096 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4160 : Segment rowTest 4160 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4224 : Segment rowTest 4224 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4288 : Segment rowTest 4288 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4352 : Segment rowTest 4352 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4416 : Segment rowTest 4416 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4480 : Segment rowTest 4480 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4544 : Segment rowTest 4544 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4608 : Segment rowTest 4608 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4672 : Segment rowTest 4672 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4736 : Segment rowTest 4736 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4800 : Segment rowTest 4800 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4864 : Segment rowTest 4864 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4928 : Segment rowTest 4928 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row4992 : Segment rowTest 4992 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5056 : Segment rowTest 5056 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5120 : Segment rowTest 5120 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5184 : Segment rowTest 5184 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5248 : Segment rowTest 5248 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5312 : Segment rowTest 5312 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5376 : Segment rowTest 5376 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5440 : Segment rowTest 5440 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5504 : Segment rowTest 5504 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5568 : Segment rowTest 5568 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5632 : Segment rowTest 5632 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5696 : Segment rowTest 5696 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5760 : Segment rowTest 5760 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5824 : Segment rowTest 5824 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5888 : Segment rowTest 5888 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row5952 : Segment rowTest 5952 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6016 : Segment rowTest 6016 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6080 : Segment rowTest 6080 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6144 : Segment rowTest 6144 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6208 : Segment rowTest 6208 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6272 : Segment rowTest 6272 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6336 : Segment rowTest 6336 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6400 : Segment rowTest 6400 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6464 : Segment rowTest 6464 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6528 : Segment rowTest 6528 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6592 : Segment rowTest 6592 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6656 : Segment rowTest 6656 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6720 : Segment rowTest 6720 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6784 : Segment rowTest 6784 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6848 : Segment rowTest 6848 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6912 : Segment rowTest 6912 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row6976 : Segment rowTest 6976 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7040 : Segment rowTest 7040 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7104 : Segment rowTest 7104 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7168 : Segment rowTest 7168 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7232 : Segment rowTest 7232 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7296 : Segment rowTest 7296 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7360 : Segment rowTest 7360 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7424 : Segment rowTest 7424 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7488 : Segment rowTest 7488 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7552 : Segment rowTest 7552 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7616 : Segment rowTest 7616 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7680 : Segment rowTest 7680 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7744 : Segment rowTest 7744 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7808 : Segment rowTest 7808 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7872 : Segment rowTest 7872 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row7936 : Segment rowTest 7936 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8000 : Segment rowTest 8000 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8064 : Segment rowTest 8064 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8128 : Segment rowTest 8128 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8192 : Segment rowTest 8192 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8256 : Segment rowTest 8256 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8320 : Segment rowTest 8320 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8384 : Segment rowTest 8384 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8448 : Segment rowTest 8448 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8512 : Segment rowTest 8512 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8576 : Segment rowTest 8576 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8640 : Segment rowTest 8640 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8704 : Segment rowTest 8704 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8768 : Segment rowTest 8768 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8832 : Segment rowTest 8832 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8896 : Segment rowTest 8896 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row8960 : Segment rowTest 8960 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9024 : Segment rowTest 9024 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9088 : Segment rowTest 9088 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9152 : Segment rowTest 9152 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9216 : Segment rowTest 9216 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9280 : Segment rowTest 9280 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9344 : Segment rowTest 9344 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9408 : Segment rowTest 9408 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9472 : Segment rowTest 9472 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9536 : Segment rowTest 9536 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9600 : Segment rowTest 9600 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9664 : Segment rowTest 9664 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9728 : Segment rowTest 9728 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9792 : Segment rowTest 9792 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9856 : Segment rowTest 9856 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9920 : Segment rowTest 9920 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row9984 : Segment rowTest 9984 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10048 : Segment rowTest 10048 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10112 : Segment rowTest 10112 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10176 : Segment rowTest 10176 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10240 : Segment rowTest 10240 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10304 : Segment rowTest 10304 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10368 : Segment rowTest 10368 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10432 : Segment rowTest 10432 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10496 : Segment rowTest 10496 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10560 : Segment rowTest 10560 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10624 : Segment rowTest 10624 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10688 : Segment rowTest 10688 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10752 : Segment rowTest 10752 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10816 : Segment rowTest 10816 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10880 : Segment rowTest 10880 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row10944 : Segment rowTest 10944 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11008 : Segment rowTest 11008 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11072 : Segment rowTest 11072 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11136 : Segment rowTest 11136 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11200 : Segment rowTest 11200 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11264 : Segment rowTest 11264 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11328 : Segment rowTest 11328 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11392 : Segment rowTest 11392 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11456 : Segment rowTest 11456 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11520 : Segment rowTest 11520 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11584 : Segment rowTest 11584 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11648 : Segment rowTest 11648 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11712 : Segment rowTest 11712 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11776 : Segment rowTest 11776 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11840 : Segment rowTest 11840 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11904 : Segment rowTest 11904 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row11968 : Segment rowTest 11968 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12032 : Segment rowTest 12032 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12096 : Segment rowTest 12096 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12160 : Segment rowTest 12160 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12224 : Segment rowTest 12224 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12288 : Segment rowTest 12288 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12352 : Segment rowTest 12352 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12416 : Segment rowTest 12416 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12480 : Segment rowTest 12480 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12544 : Segment rowTest 12544 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12608 : Segment rowTest 12608 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12672 : Segment rowTest 12672 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12736 : Segment rowTest 12736 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12800 : Segment rowTest 12800 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12864 : Segment rowTest 12864 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12928 : Segment rowTest 12928 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row12992 : Segment rowTest 12992 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13056 : Segment rowTest 13056 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13120 : Segment rowTest 13120 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13184 : Segment rowTest 13184 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13248 : Segment rowTest 13248 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13312 : Segment rowTest 13312 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13376 : Segment rowTest 13376 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13440 : Segment rowTest 13440 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13504 : Segment rowTest 13504 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13568 : Segment rowTest 13568 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13632 : Segment rowTest 13632 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13696 : Segment rowTest 13696 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13760 : Segment rowTest 13760 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13824 : Segment rowTest 13824 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13888 : Segment rowTest 13888 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row13952 : Segment rowTest 13952 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14016 : Segment rowTest 14016 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14080 : Segment rowTest 14080 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14144 : Segment rowTest 14144 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14208 : Segment rowTest 14208 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14272 : Segment rowTest 14272 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14336 : Segment rowTest 14336 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14400 : Segment rowTest 14400 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14464 : Segment rowTest 14464 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14528 : Segment rowTest 14528 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14592 : Segment rowTest 14592 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14656 : Segment rowTest 14656 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14720 : Segment rowTest 14720 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14784 : Segment rowTest 14784 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14848 : Segment rowTest 14848 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem row14912 : Segment rowTest 14912 55 := interval _ _ (by decide)

private theorem rowinterval0to128 : Segment rowTest 0 128 := merge row0 row64

private theorem rowinterval128to256 : Segment rowTest 128 128 := merge row128 row192

private theorem rowinterval256to384 : Segment rowTest 256 128 := merge row256 row320

private theorem rowinterval384to512 : Segment rowTest 384 128 := merge row384 row448

private theorem rowinterval512to640 : Segment rowTest 512 128 := merge row512 row576

private theorem rowinterval640to768 : Segment rowTest 640 128 := merge row640 row704

private theorem rowinterval768to896 : Segment rowTest 768 128 := merge row768 row832

private theorem rowinterval896to1024 : Segment rowTest 896 128 := merge row896 row960

private theorem rowinterval1024to1152 : Segment rowTest 1024 128 := merge row1024 row1088

private theorem rowinterval1152to1280 : Segment rowTest 1152 128 := merge row1152 row1216

private theorem rowinterval1280to1408 : Segment rowTest 1280 128 := merge row1280 row1344

private theorem rowinterval1408to1536 : Segment rowTest 1408 128 := merge row1408 row1472

private theorem rowinterval1536to1664 : Segment rowTest 1536 128 := merge row1536 row1600

private theorem rowinterval1664to1792 : Segment rowTest 1664 128 := merge row1664 row1728

private theorem rowinterval1792to1920 : Segment rowTest 1792 128 := merge row1792 row1856

private theorem rowinterval1920to2048 : Segment rowTest 1920 128 := merge row1920 row1984

private theorem rowinterval2048to2176 : Segment rowTest 2048 128 := merge row2048 row2112

private theorem rowinterval2176to2304 : Segment rowTest 2176 128 := merge row2176 row2240

private theorem rowinterval2304to2432 : Segment rowTest 2304 128 := merge row2304 row2368

private theorem rowinterval2432to2560 : Segment rowTest 2432 128 := merge row2432 row2496

private theorem rowinterval2560to2688 : Segment rowTest 2560 128 := merge row2560 row2624

private theorem rowinterval2688to2816 : Segment rowTest 2688 128 := merge row2688 row2752

private theorem rowinterval2816to2944 : Segment rowTest 2816 128 := merge row2816 row2880

private theorem rowinterval2944to3072 : Segment rowTest 2944 128 := merge row2944 row3008

private theorem rowinterval3072to3200 : Segment rowTest 3072 128 := merge row3072 row3136

private theorem rowinterval3200to3328 : Segment rowTest 3200 128 := merge row3200 row3264

private theorem rowinterval3328to3456 : Segment rowTest 3328 128 := merge row3328 row3392

private theorem rowinterval3456to3584 : Segment rowTest 3456 128 := merge row3456 row3520

private theorem rowinterval3584to3712 : Segment rowTest 3584 128 := merge row3584 row3648

private theorem rowinterval3712to3840 : Segment rowTest 3712 128 := merge row3712 row3776

private theorem rowinterval3840to3968 : Segment rowTest 3840 128 := merge row3840 row3904

private theorem rowinterval3968to4096 : Segment rowTest 3968 128 := merge row3968 row4032

private theorem rowinterval4096to4224 : Segment rowTest 4096 128 := merge row4096 row4160

private theorem rowinterval4224to4352 : Segment rowTest 4224 128 := merge row4224 row4288

private theorem rowinterval4352to4480 : Segment rowTest 4352 128 := merge row4352 row4416

private theorem rowinterval4480to4608 : Segment rowTest 4480 128 := merge row4480 row4544

private theorem rowinterval4608to4736 : Segment rowTest 4608 128 := merge row4608 row4672

private theorem rowinterval4736to4864 : Segment rowTest 4736 128 := merge row4736 row4800

private theorem rowinterval4864to4992 : Segment rowTest 4864 128 := merge row4864 row4928

private theorem rowinterval4992to5120 : Segment rowTest 4992 128 := merge row4992 row5056

private theorem rowinterval5120to5248 : Segment rowTest 5120 128 := merge row5120 row5184

private theorem rowinterval5248to5376 : Segment rowTest 5248 128 := merge row5248 row5312

private theorem rowinterval5376to5504 : Segment rowTest 5376 128 := merge row5376 row5440

private theorem rowinterval5504to5632 : Segment rowTest 5504 128 := merge row5504 row5568

private theorem rowinterval5632to5760 : Segment rowTest 5632 128 := merge row5632 row5696

private theorem rowinterval5760to5888 : Segment rowTest 5760 128 := merge row5760 row5824

private theorem rowinterval5888to6016 : Segment rowTest 5888 128 := merge row5888 row5952

private theorem rowinterval6016to6144 : Segment rowTest 6016 128 := merge row6016 row6080

private theorem rowinterval6144to6272 : Segment rowTest 6144 128 := merge row6144 row6208

private theorem rowinterval6272to6400 : Segment rowTest 6272 128 := merge row6272 row6336

private theorem rowinterval6400to6528 : Segment rowTest 6400 128 := merge row6400 row6464

private theorem rowinterval6528to6656 : Segment rowTest 6528 128 := merge row6528 row6592

private theorem rowinterval6656to6784 : Segment rowTest 6656 128 := merge row6656 row6720

private theorem rowinterval6784to6912 : Segment rowTest 6784 128 := merge row6784 row6848

private theorem rowinterval6912to7040 : Segment rowTest 6912 128 := merge row6912 row6976

private theorem rowinterval7040to7168 : Segment rowTest 7040 128 := merge row7040 row7104

private theorem rowinterval7168to7296 : Segment rowTest 7168 128 := merge row7168 row7232

private theorem rowinterval7296to7424 : Segment rowTest 7296 128 := merge row7296 row7360

private theorem rowinterval7424to7552 : Segment rowTest 7424 128 := merge row7424 row7488

private theorem rowinterval7552to7680 : Segment rowTest 7552 128 := merge row7552 row7616

private theorem rowinterval7680to7808 : Segment rowTest 7680 128 := merge row7680 row7744

private theorem rowinterval7808to7936 : Segment rowTest 7808 128 := merge row7808 row7872

private theorem rowinterval7936to8064 : Segment rowTest 7936 128 := merge row7936 row8000

private theorem rowinterval8064to8192 : Segment rowTest 8064 128 := merge row8064 row8128

private theorem rowinterval8192to8320 : Segment rowTest 8192 128 := merge row8192 row8256

private theorem rowinterval8320to8448 : Segment rowTest 8320 128 := merge row8320 row8384

private theorem rowinterval8448to8576 : Segment rowTest 8448 128 := merge row8448 row8512

private theorem rowinterval8576to8704 : Segment rowTest 8576 128 := merge row8576 row8640

private theorem rowinterval8704to8832 : Segment rowTest 8704 128 := merge row8704 row8768

private theorem rowinterval8832to8960 : Segment rowTest 8832 128 := merge row8832 row8896

private theorem rowinterval8960to9088 : Segment rowTest 8960 128 := merge row8960 row9024

private theorem rowinterval9088to9216 : Segment rowTest 9088 128 := merge row9088 row9152

private theorem rowinterval9216to9344 : Segment rowTest 9216 128 := merge row9216 row9280

private theorem rowinterval9344to9472 : Segment rowTest 9344 128 := merge row9344 row9408

private theorem rowinterval9472to9600 : Segment rowTest 9472 128 := merge row9472 row9536

private theorem rowinterval9600to9728 : Segment rowTest 9600 128 := merge row9600 row9664

private theorem rowinterval9728to9856 : Segment rowTest 9728 128 := merge row9728 row9792

private theorem rowinterval9856to9984 : Segment rowTest 9856 128 := merge row9856 row9920

private theorem rowinterval9984to10112 : Segment rowTest 9984 128 := merge row9984 row10048

private theorem rowinterval10112to10240 : Segment rowTest 10112 128 := merge row10112 row10176

private theorem rowinterval10240to10368 : Segment rowTest 10240 128 := merge row10240 row10304

private theorem rowinterval10368to10496 : Segment rowTest 10368 128 := merge row10368 row10432

private theorem rowinterval10496to10624 : Segment rowTest 10496 128 := merge row10496 row10560

private theorem rowinterval10624to10752 : Segment rowTest 10624 128 := merge row10624 row10688

private theorem rowinterval10752to10880 : Segment rowTest 10752 128 := merge row10752 row10816

private theorem rowinterval10880to11008 : Segment rowTest 10880 128 := merge row10880 row10944

private theorem rowinterval11008to11136 : Segment rowTest 11008 128 := merge row11008 row11072

private theorem rowinterval11136to11264 : Segment rowTest 11136 128 := merge row11136 row11200

private theorem rowinterval11264to11392 : Segment rowTest 11264 128 := merge row11264 row11328

private theorem rowinterval11392to11520 : Segment rowTest 11392 128 := merge row11392 row11456

private theorem rowinterval11520to11648 : Segment rowTest 11520 128 := merge row11520 row11584

private theorem rowinterval11648to11776 : Segment rowTest 11648 128 := merge row11648 row11712

private theorem rowinterval11776to11904 : Segment rowTest 11776 128 := merge row11776 row11840

private theorem rowinterval11904to12032 : Segment rowTest 11904 128 := merge row11904 row11968

private theorem rowinterval12032to12160 : Segment rowTest 12032 128 := merge row12032 row12096

private theorem rowinterval12160to12288 : Segment rowTest 12160 128 := merge row12160 row12224

private theorem rowinterval12288to12416 : Segment rowTest 12288 128 := merge row12288 row12352

private theorem rowinterval12416to12544 : Segment rowTest 12416 128 := merge row12416 row12480

private theorem rowinterval12544to12672 : Segment rowTest 12544 128 := merge row12544 row12608

private theorem rowinterval12672to12800 : Segment rowTest 12672 128 := merge row12672 row12736

private theorem rowinterval12800to12928 : Segment rowTest 12800 128 := merge row12800 row12864

private theorem rowinterval12928to13056 : Segment rowTest 12928 128 := merge row12928 row12992

private theorem rowinterval13056to13184 : Segment rowTest 13056 128 := merge row13056 row13120

private theorem rowinterval13184to13312 : Segment rowTest 13184 128 := merge row13184 row13248

private theorem rowinterval13312to13440 : Segment rowTest 13312 128 := merge row13312 row13376

private theorem rowinterval13440to13568 : Segment rowTest 13440 128 := merge row13440 row13504

private theorem rowinterval13568to13696 : Segment rowTest 13568 128 := merge row13568 row13632

private theorem rowinterval13696to13824 : Segment rowTest 13696 128 := merge row13696 row13760

private theorem rowinterval13824to13952 : Segment rowTest 13824 128 := merge row13824 row13888

private theorem rowinterval13952to14080 : Segment rowTest 13952 128 := merge row13952 row14016

private theorem rowinterval14080to14208 : Segment rowTest 14080 128 := merge row14080 row14144

private theorem rowinterval14208to14336 : Segment rowTest 14208 128 := merge row14208 row14272

private theorem rowinterval14336to14464 : Segment rowTest 14336 128 := merge row14336 row14400

private theorem rowinterval14464to14592 : Segment rowTest 14464 128 := merge row14464 row14528

private theorem rowinterval14592to14720 : Segment rowTest 14592 128 := merge row14592 row14656

private theorem rowinterval14720to14848 : Segment rowTest 14720 128 := merge row14720 row14784

private theorem rowinterval14848to14967 : Segment rowTest 14848 119 := merge row14848 row14912

private theorem rowinterval0to256 : Segment rowTest 0 256 := merge rowinterval0to128 rowinterval128to256

private theorem rowinterval256to512 : Segment rowTest 256 256 := merge rowinterval256to384 rowinterval384to512

private theorem rowinterval512to768 : Segment rowTest 512 256 := merge rowinterval512to640 rowinterval640to768

private theorem rowinterval768to1024 : Segment rowTest 768 256 := merge rowinterval768to896 rowinterval896to1024

private theorem rowinterval1024to1280 : Segment rowTest 1024 256 := merge rowinterval1024to1152 rowinterval1152to1280

private theorem rowinterval1280to1536 : Segment rowTest 1280 256 := merge rowinterval1280to1408 rowinterval1408to1536

private theorem rowinterval1536to1792 : Segment rowTest 1536 256 := merge rowinterval1536to1664 rowinterval1664to1792

private theorem rowinterval1792to2048 : Segment rowTest 1792 256 := merge rowinterval1792to1920 rowinterval1920to2048

private theorem rowinterval2048to2304 : Segment rowTest 2048 256 := merge rowinterval2048to2176 rowinterval2176to2304

private theorem rowinterval2304to2560 : Segment rowTest 2304 256 := merge rowinterval2304to2432 rowinterval2432to2560

private theorem rowinterval2560to2816 : Segment rowTest 2560 256 := merge rowinterval2560to2688 rowinterval2688to2816

private theorem rowinterval2816to3072 : Segment rowTest 2816 256 := merge rowinterval2816to2944 rowinterval2944to3072

private theorem rowinterval3072to3328 : Segment rowTest 3072 256 := merge rowinterval3072to3200 rowinterval3200to3328

private theorem rowinterval3328to3584 : Segment rowTest 3328 256 := merge rowinterval3328to3456 rowinterval3456to3584

private theorem rowinterval3584to3840 : Segment rowTest 3584 256 := merge rowinterval3584to3712 rowinterval3712to3840

private theorem rowinterval3840to4096 : Segment rowTest 3840 256 := merge rowinterval3840to3968 rowinterval3968to4096

private theorem rowinterval4096to4352 : Segment rowTest 4096 256 := merge rowinterval4096to4224 rowinterval4224to4352

private theorem rowinterval4352to4608 : Segment rowTest 4352 256 := merge rowinterval4352to4480 rowinterval4480to4608

private theorem rowinterval4608to4864 : Segment rowTest 4608 256 := merge rowinterval4608to4736 rowinterval4736to4864

private theorem rowinterval4864to5120 : Segment rowTest 4864 256 := merge rowinterval4864to4992 rowinterval4992to5120

private theorem rowinterval5120to5376 : Segment rowTest 5120 256 := merge rowinterval5120to5248 rowinterval5248to5376

private theorem rowinterval5376to5632 : Segment rowTest 5376 256 := merge rowinterval5376to5504 rowinterval5504to5632

private theorem rowinterval5632to5888 : Segment rowTest 5632 256 := merge rowinterval5632to5760 rowinterval5760to5888

private theorem rowinterval5888to6144 : Segment rowTest 5888 256 := merge rowinterval5888to6016 rowinterval6016to6144

private theorem rowinterval6144to6400 : Segment rowTest 6144 256 := merge rowinterval6144to6272 rowinterval6272to6400

private theorem rowinterval6400to6656 : Segment rowTest 6400 256 := merge rowinterval6400to6528 rowinterval6528to6656

private theorem rowinterval6656to6912 : Segment rowTest 6656 256 := merge rowinterval6656to6784 rowinterval6784to6912

private theorem rowinterval6912to7168 : Segment rowTest 6912 256 := merge rowinterval6912to7040 rowinterval7040to7168

private theorem rowinterval7168to7424 : Segment rowTest 7168 256 := merge rowinterval7168to7296 rowinterval7296to7424

private theorem rowinterval7424to7680 : Segment rowTest 7424 256 := merge rowinterval7424to7552 rowinterval7552to7680

private theorem rowinterval7680to7936 : Segment rowTest 7680 256 := merge rowinterval7680to7808 rowinterval7808to7936

private theorem rowinterval7936to8192 : Segment rowTest 7936 256 := merge rowinterval7936to8064 rowinterval8064to8192

private theorem rowinterval8192to8448 : Segment rowTest 8192 256 := merge rowinterval8192to8320 rowinterval8320to8448

private theorem rowinterval8448to8704 : Segment rowTest 8448 256 := merge rowinterval8448to8576 rowinterval8576to8704

private theorem rowinterval8704to8960 : Segment rowTest 8704 256 := merge rowinterval8704to8832 rowinterval8832to8960

private theorem rowinterval8960to9216 : Segment rowTest 8960 256 := merge rowinterval8960to9088 rowinterval9088to9216

private theorem rowinterval9216to9472 : Segment rowTest 9216 256 := merge rowinterval9216to9344 rowinterval9344to9472

private theorem rowinterval9472to9728 : Segment rowTest 9472 256 := merge rowinterval9472to9600 rowinterval9600to9728

private theorem rowinterval9728to9984 : Segment rowTest 9728 256 := merge rowinterval9728to9856 rowinterval9856to9984

private theorem rowinterval9984to10240 : Segment rowTest 9984 256 := merge rowinterval9984to10112 rowinterval10112to10240

private theorem rowinterval10240to10496 : Segment rowTest 10240 256 := merge rowinterval10240to10368 rowinterval10368to10496

private theorem rowinterval10496to10752 : Segment rowTest 10496 256 := merge rowinterval10496to10624 rowinterval10624to10752

private theorem rowinterval10752to11008 : Segment rowTest 10752 256 := merge rowinterval10752to10880 rowinterval10880to11008

private theorem rowinterval11008to11264 : Segment rowTest 11008 256 := merge rowinterval11008to11136 rowinterval11136to11264

private theorem rowinterval11264to11520 : Segment rowTest 11264 256 := merge rowinterval11264to11392 rowinterval11392to11520

private theorem rowinterval11520to11776 : Segment rowTest 11520 256 := merge rowinterval11520to11648 rowinterval11648to11776

private theorem rowinterval11776to12032 : Segment rowTest 11776 256 := merge rowinterval11776to11904 rowinterval11904to12032

private theorem rowinterval12032to12288 : Segment rowTest 12032 256 := merge rowinterval12032to12160 rowinterval12160to12288

private theorem rowinterval12288to12544 : Segment rowTest 12288 256 := merge rowinterval12288to12416 rowinterval12416to12544

private theorem rowinterval12544to12800 : Segment rowTest 12544 256 := merge rowinterval12544to12672 rowinterval12672to12800

private theorem rowinterval12800to13056 : Segment rowTest 12800 256 := merge rowinterval12800to12928 rowinterval12928to13056

private theorem rowinterval13056to13312 : Segment rowTest 13056 256 := merge rowinterval13056to13184 rowinterval13184to13312

private theorem rowinterval13312to13568 : Segment rowTest 13312 256 := merge rowinterval13312to13440 rowinterval13440to13568

private theorem rowinterval13568to13824 : Segment rowTest 13568 256 := merge rowinterval13568to13696 rowinterval13696to13824

private theorem rowinterval13824to14080 : Segment rowTest 13824 256 := merge rowinterval13824to13952 rowinterval13952to14080

private theorem rowinterval14080to14336 : Segment rowTest 14080 256 := merge rowinterval14080to14208 rowinterval14208to14336

private theorem rowinterval14336to14592 : Segment rowTest 14336 256 := merge rowinterval14336to14464 rowinterval14464to14592

private theorem rowinterval14592to14848 : Segment rowTest 14592 256 := merge rowinterval14592to14720 rowinterval14720to14848

private theorem rowinterval0to512 : Segment rowTest 0 512 := merge rowinterval0to256 rowinterval256to512

private theorem rowinterval512to1024 : Segment rowTest 512 512 := merge rowinterval512to768 rowinterval768to1024

private theorem rowinterval1024to1536 : Segment rowTest 1024 512 := merge rowinterval1024to1280 rowinterval1280to1536

private theorem rowinterval1536to2048 : Segment rowTest 1536 512 := merge rowinterval1536to1792 rowinterval1792to2048

private theorem rowinterval2048to2560 : Segment rowTest 2048 512 := merge rowinterval2048to2304 rowinterval2304to2560

private theorem rowinterval2560to3072 : Segment rowTest 2560 512 := merge rowinterval2560to2816 rowinterval2816to3072

private theorem rowinterval3072to3584 : Segment rowTest 3072 512 := merge rowinterval3072to3328 rowinterval3328to3584

private theorem rowinterval3584to4096 : Segment rowTest 3584 512 := merge rowinterval3584to3840 rowinterval3840to4096

private theorem rowinterval4096to4608 : Segment rowTest 4096 512 := merge rowinterval4096to4352 rowinterval4352to4608

private theorem rowinterval4608to5120 : Segment rowTest 4608 512 := merge rowinterval4608to4864 rowinterval4864to5120

private theorem rowinterval5120to5632 : Segment rowTest 5120 512 := merge rowinterval5120to5376 rowinterval5376to5632

private theorem rowinterval5632to6144 : Segment rowTest 5632 512 := merge rowinterval5632to5888 rowinterval5888to6144

private theorem rowinterval6144to6656 : Segment rowTest 6144 512 := merge rowinterval6144to6400 rowinterval6400to6656

private theorem rowinterval6656to7168 : Segment rowTest 6656 512 := merge rowinterval6656to6912 rowinterval6912to7168

private theorem rowinterval7168to7680 : Segment rowTest 7168 512 := merge rowinterval7168to7424 rowinterval7424to7680

private theorem rowinterval7680to8192 : Segment rowTest 7680 512 := merge rowinterval7680to7936 rowinterval7936to8192

private theorem rowinterval8192to8704 : Segment rowTest 8192 512 := merge rowinterval8192to8448 rowinterval8448to8704

private theorem rowinterval8704to9216 : Segment rowTest 8704 512 := merge rowinterval8704to8960 rowinterval8960to9216

private theorem rowinterval9216to9728 : Segment rowTest 9216 512 := merge rowinterval9216to9472 rowinterval9472to9728

private theorem rowinterval9728to10240 : Segment rowTest 9728 512 := merge rowinterval9728to9984 rowinterval9984to10240

private theorem rowinterval10240to10752 : Segment rowTest 10240 512 := merge rowinterval10240to10496 rowinterval10496to10752

private theorem rowinterval10752to11264 : Segment rowTest 10752 512 := merge rowinterval10752to11008 rowinterval11008to11264

private theorem rowinterval11264to11776 : Segment rowTest 11264 512 := merge rowinterval11264to11520 rowinterval11520to11776

private theorem rowinterval11776to12288 : Segment rowTest 11776 512 := merge rowinterval11776to12032 rowinterval12032to12288

private theorem rowinterval12288to12800 : Segment rowTest 12288 512 := merge rowinterval12288to12544 rowinterval12544to12800

private theorem rowinterval12800to13312 : Segment rowTest 12800 512 := merge rowinterval12800to13056 rowinterval13056to13312

private theorem rowinterval13312to13824 : Segment rowTest 13312 512 := merge rowinterval13312to13568 rowinterval13568to13824

private theorem rowinterval13824to14336 : Segment rowTest 13824 512 := merge rowinterval13824to14080 rowinterval14080to14336

private theorem rowinterval14336to14848 : Segment rowTest 14336 512 := merge rowinterval14336to14592 rowinterval14592to14848

private theorem rowinterval0to1024 : Segment rowTest 0 1024 := merge rowinterval0to512 rowinterval512to1024

private theorem rowinterval1024to2048 : Segment rowTest 1024 1024 := merge rowinterval1024to1536 rowinterval1536to2048

private theorem rowinterval2048to3072 : Segment rowTest 2048 1024 := merge rowinterval2048to2560 rowinterval2560to3072

private theorem rowinterval3072to4096 : Segment rowTest 3072 1024 := merge rowinterval3072to3584 rowinterval3584to4096

private theorem rowinterval4096to5120 : Segment rowTest 4096 1024 := merge rowinterval4096to4608 rowinterval4608to5120

private theorem rowinterval5120to6144 : Segment rowTest 5120 1024 := merge rowinterval5120to5632 rowinterval5632to6144

private theorem rowinterval6144to7168 : Segment rowTest 6144 1024 := merge rowinterval6144to6656 rowinterval6656to7168

private theorem rowinterval7168to8192 : Segment rowTest 7168 1024 := merge rowinterval7168to7680 rowinterval7680to8192

private theorem rowinterval8192to9216 : Segment rowTest 8192 1024 := merge rowinterval8192to8704 rowinterval8704to9216

private theorem rowinterval9216to10240 : Segment rowTest 9216 1024 := merge rowinterval9216to9728 rowinterval9728to10240

private theorem rowinterval10240to11264 : Segment rowTest 10240 1024 := merge rowinterval10240to10752 rowinterval10752to11264

private theorem rowinterval11264to12288 : Segment rowTest 11264 1024 := merge rowinterval11264to11776 rowinterval11776to12288

private theorem rowinterval12288to13312 : Segment rowTest 12288 1024 := merge rowinterval12288to12800 rowinterval12800to13312

private theorem rowinterval13312to14336 : Segment rowTest 13312 1024 := merge rowinterval13312to13824 rowinterval13824to14336

private theorem rowinterval14336to14967 : Segment rowTest 14336 631 := merge rowinterval14336to14848 rowinterval14848to14967

private theorem rowinterval0to2048 : Segment rowTest 0 2048 := merge rowinterval0to1024 rowinterval1024to2048

private theorem rowinterval2048to4096 : Segment rowTest 2048 2048 := merge rowinterval2048to3072 rowinterval3072to4096

private theorem rowinterval4096to6144 : Segment rowTest 4096 2048 := merge rowinterval4096to5120 rowinterval5120to6144

private theorem rowinterval6144to8192 : Segment rowTest 6144 2048 := merge rowinterval6144to7168 rowinterval7168to8192

private theorem rowinterval8192to10240 : Segment rowTest 8192 2048 := merge rowinterval8192to9216 rowinterval9216to10240

private theorem rowinterval10240to12288 : Segment rowTest 10240 2048 := merge rowinterval10240to11264 rowinterval11264to12288

private theorem rowinterval12288to14336 : Segment rowTest 12288 2048 := merge rowinterval12288to13312 rowinterval13312to14336

private theorem rowinterval0to4096 : Segment rowTest 0 4096 := merge rowinterval0to2048 rowinterval2048to4096

private theorem rowinterval4096to8192 : Segment rowTest 4096 4096 := merge rowinterval4096to6144 rowinterval6144to8192

private theorem rowinterval8192to12288 : Segment rowTest 8192 4096 := merge rowinterval8192to10240 rowinterval10240to12288

private theorem rowinterval12288to14967 : Segment rowTest 12288 2679 := merge rowinterval12288to14336 rowinterval14336to14967

private theorem rowinterval0to8192 : Segment rowTest 0 8192 := merge rowinterval0to4096 rowinterval4096to8192

private theorem rowinterval8192to14967 : Segment rowTest 8192 6775 := merge rowinterval8192to12288 rowinterval12288to14967

private theorem rowinterval0to14967 : Segment rowTest 0 14967 := merge rowinterval0to8192 rowinterval8192to14967

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query0 : Segment request 0 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query64 : Segment request 64 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query128 : Segment request 128 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query192 : Segment request 192 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query256 : Segment request 256 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query320 : Segment request 320 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query384 : Segment request 384 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query448 : Segment request 448 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query512 : Segment request 512 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query576 : Segment request 576 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query640 : Segment request 640 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query704 : Segment request 704 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query768 : Segment request 768 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query832 : Segment request 832 64 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem query896 : Segment request 896 64 := interval _ _ (by decide)

private theorem queryinterval0to128 : Segment request 0 128 := merge query0 query64

private theorem queryinterval128to256 : Segment request 128 128 := merge query128 query192

private theorem queryinterval256to384 : Segment request 256 128 := merge query256 query320

private theorem queryinterval384to512 : Segment request 384 128 := merge query384 query448

private theorem queryinterval512to640 : Segment request 512 128 := merge query512 query576

private theorem queryinterval640to768 : Segment request 640 128 := merge query640 query704

private theorem queryinterval768to896 : Segment request 768 128 := merge query768 query832

private theorem queryinterval0to256 : Segment request 0 256 := merge queryinterval0to128 queryinterval128to256

private theorem queryinterval256to512 : Segment request 256 256 := merge queryinterval256to384 queryinterval384to512

private theorem queryinterval512to768 : Segment request 512 256 := merge queryinterval512to640 queryinterval640to768

private theorem queryinterval768to960 : Segment request 768 192 := merge queryinterval768to896 query896

private theorem queryinterval0to512 : Segment request 0 512 := merge queryinterval0to256 queryinterval256to512

private theorem queryinterval512to960 : Segment request 512 448 := merge queryinterval512to768 queryinterval768to960

private theorem queryinterval0to960 : Segment request 0 960 := merge queryinterval0to512 queryinterval512to960


theorem all_rows : ∀ i<count, rowTest i=true := fun i hi => rowinterval0to14967 i (Nat.zero_le _) hi

theorem all_queries (m j s : Nat) (hm : m<4) (hj : j<15) (hs : s<16) :
    obligations m j s=true := by
  have h := queryinterval0to960 (240*m+16*j+s) (by omega) (by omega)
  unfold request at h
  conv at h =>
    lhs
    arg 1; rw [show (240*m+16*j+s)/240=m by omega]
  simpa only [show ((240*m+16*j+s)/16)%15=j by omega,show (240*m+16*j+s)%16=s by omega] using h

/-- The 960 finite closure implications hold for every Boolean assignment
to the 36 controller-edge variables and every model of the recorded diagram. -/
theorem workerClosure {p value} (M : Model p value)
    (m j s : Nat) (hm : m<4) (hj : j<15) (hs : s<16) :
    let u := m+(j-7)
    let d := m+(7-j)
    value (anchor u d s)=true →
      value (anchor (u+1-s%2) (d+s%2) (s^^^1))=true := by
  have q := all_queries m j s hm hj hs
  rcases Bool.or_eq_true_iff.mp q with h|h
  · exact trivial_sound M h
  · exact rows_sound M all_rows _ _ h

#print axioms workerClosure
end MalkisInclusion