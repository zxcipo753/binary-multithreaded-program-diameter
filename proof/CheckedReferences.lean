import BDDInterpretation
namespace MalkisRefs
open MalkisInclusion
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


set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part0 : Segment valid 0 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part256 : Segment valid 256 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part512 : Segment valid 512 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part768 : Segment valid 768 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part1024 : Segment valid 1024 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part1280 : Segment valid 1280 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part1536 : Segment valid 1536 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part1792 : Segment valid 1792 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part2048 : Segment valid 2048 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part2304 : Segment valid 2304 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part2560 : Segment valid 2560 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part2816 : Segment valid 2816 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part3072 : Segment valid 3072 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part3328 : Segment valid 3328 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part3584 : Segment valid 3584 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part3840 : Segment valid 3840 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part4096 : Segment valid 4096 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part4352 : Segment valid 4352 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part4608 : Segment valid 4608 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part4864 : Segment valid 4864 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part5120 : Segment valid 5120 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part5376 : Segment valid 5376 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part5632 : Segment valid 5632 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part5888 : Segment valid 5888 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part6144 : Segment valid 6144 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part6400 : Segment valid 6400 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part6656 : Segment valid 6656 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part6912 : Segment valid 6912 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part7168 : Segment valid 7168 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part7424 : Segment valid 7424 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part7680 : Segment valid 7680 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part7936 : Segment valid 7936 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part8192 : Segment valid 8192 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part8448 : Segment valid 8448 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part8704 : Segment valid 8704 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part8960 : Segment valid 8960 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part9216 : Segment valid 9216 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part9472 : Segment valid 9472 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part9728 : Segment valid 9728 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part9984 : Segment valid 9984 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part10240 : Segment valid 10240 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part10496 : Segment valid 10496 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part10752 : Segment valid 10752 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part11008 : Segment valid 11008 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part11264 : Segment valid 11264 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part11520 : Segment valid 11520 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part11776 : Segment valid 11776 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part12032 : Segment valid 12032 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part12288 : Segment valid 12288 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part12544 : Segment valid 12544 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part12800 : Segment valid 12800 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part13056 : Segment valid 13056 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part13312 : Segment valid 13312 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part13568 : Segment valid 13568 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part13824 : Segment valid 13824 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part14080 : Segment valid 14080 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part14336 : Segment valid 14336 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part14592 : Segment valid 14592 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part14848 : Segment valid 14848 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part15104 : Segment valid 15104 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part15360 : Segment valid 15360 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part15616 : Segment valid 15616 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part15872 : Segment valid 15872 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part16128 : Segment valid 16128 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part16384 : Segment valid 16384 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part16640 : Segment valid 16640 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part16896 : Segment valid 16896 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part17152 : Segment valid 17152 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part17408 : Segment valid 17408 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part17664 : Segment valid 17664 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part17920 : Segment valid 17920 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part18176 : Segment valid 18176 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part18432 : Segment valid 18432 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part18688 : Segment valid 18688 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part18944 : Segment valid 18944 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part19200 : Segment valid 19200 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part19456 : Segment valid 19456 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part19712 : Segment valid 19712 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part19968 : Segment valid 19968 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part20224 : Segment valid 20224 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part20480 : Segment valid 20480 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part20736 : Segment valid 20736 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part20992 : Segment valid 20992 256 := interval _ _ (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2200000 in
private theorem part21248 : Segment valid 21248 13 := interval _ _ (by decide)

private theorem r0to512 : Segment valid 0 512 := merge part0 part256

private theorem r512to1024 : Segment valid 512 512 := merge part512 part768

private theorem r1024to1536 : Segment valid 1024 512 := merge part1024 part1280

private theorem r1536to2048 : Segment valid 1536 512 := merge part1536 part1792

private theorem r2048to2560 : Segment valid 2048 512 := merge part2048 part2304

private theorem r2560to3072 : Segment valid 2560 512 := merge part2560 part2816

private theorem r3072to3584 : Segment valid 3072 512 := merge part3072 part3328

private theorem r3584to4096 : Segment valid 3584 512 := merge part3584 part3840

private theorem r4096to4608 : Segment valid 4096 512 := merge part4096 part4352

private theorem r4608to5120 : Segment valid 4608 512 := merge part4608 part4864

private theorem r5120to5632 : Segment valid 5120 512 := merge part5120 part5376

private theorem r5632to6144 : Segment valid 5632 512 := merge part5632 part5888

private theorem r6144to6656 : Segment valid 6144 512 := merge part6144 part6400

private theorem r6656to7168 : Segment valid 6656 512 := merge part6656 part6912

private theorem r7168to7680 : Segment valid 7168 512 := merge part7168 part7424

private theorem r7680to8192 : Segment valid 7680 512 := merge part7680 part7936

private theorem r8192to8704 : Segment valid 8192 512 := merge part8192 part8448

private theorem r8704to9216 : Segment valid 8704 512 := merge part8704 part8960

private theorem r9216to9728 : Segment valid 9216 512 := merge part9216 part9472

private theorem r9728to10240 : Segment valid 9728 512 := merge part9728 part9984

private theorem r10240to10752 : Segment valid 10240 512 := merge part10240 part10496

private theorem r10752to11264 : Segment valid 10752 512 := merge part10752 part11008

private theorem r11264to11776 : Segment valid 11264 512 := merge part11264 part11520

private theorem r11776to12288 : Segment valid 11776 512 := merge part11776 part12032

private theorem r12288to12800 : Segment valid 12288 512 := merge part12288 part12544

private theorem r12800to13312 : Segment valid 12800 512 := merge part12800 part13056

private theorem r13312to13824 : Segment valid 13312 512 := merge part13312 part13568

private theorem r13824to14336 : Segment valid 13824 512 := merge part13824 part14080

private theorem r14336to14848 : Segment valid 14336 512 := merge part14336 part14592

private theorem r14848to15360 : Segment valid 14848 512 := merge part14848 part15104

private theorem r15360to15872 : Segment valid 15360 512 := merge part15360 part15616

private theorem r15872to16384 : Segment valid 15872 512 := merge part15872 part16128

private theorem r16384to16896 : Segment valid 16384 512 := merge part16384 part16640

private theorem r16896to17408 : Segment valid 16896 512 := merge part16896 part17152

private theorem r17408to17920 : Segment valid 17408 512 := merge part17408 part17664

private theorem r17920to18432 : Segment valid 17920 512 := merge part17920 part18176

private theorem r18432to18944 : Segment valid 18432 512 := merge part18432 part18688

private theorem r18944to19456 : Segment valid 18944 512 := merge part18944 part19200

private theorem r19456to19968 : Segment valid 19456 512 := merge part19456 part19712

private theorem r19968to20480 : Segment valid 19968 512 := merge part19968 part20224

private theorem r20480to20992 : Segment valid 20480 512 := merge part20480 part20736

private theorem r20992to21261 : Segment valid 20992 269 := merge part20992 part21248

private theorem r0to1024 : Segment valid 0 1024 := merge r0to512 r512to1024

private theorem r1024to2048 : Segment valid 1024 1024 := merge r1024to1536 r1536to2048

private theorem r2048to3072 : Segment valid 2048 1024 := merge r2048to2560 r2560to3072

private theorem r3072to4096 : Segment valid 3072 1024 := merge r3072to3584 r3584to4096

private theorem r4096to5120 : Segment valid 4096 1024 := merge r4096to4608 r4608to5120

private theorem r5120to6144 : Segment valid 5120 1024 := merge r5120to5632 r5632to6144

private theorem r6144to7168 : Segment valid 6144 1024 := merge r6144to6656 r6656to7168

private theorem r7168to8192 : Segment valid 7168 1024 := merge r7168to7680 r7680to8192

private theorem r8192to9216 : Segment valid 8192 1024 := merge r8192to8704 r8704to9216

private theorem r9216to10240 : Segment valid 9216 1024 := merge r9216to9728 r9728to10240

private theorem r10240to11264 : Segment valid 10240 1024 := merge r10240to10752 r10752to11264

private theorem r11264to12288 : Segment valid 11264 1024 := merge r11264to11776 r11776to12288

private theorem r12288to13312 : Segment valid 12288 1024 := merge r12288to12800 r12800to13312

private theorem r13312to14336 : Segment valid 13312 1024 := merge r13312to13824 r13824to14336

private theorem r14336to15360 : Segment valid 14336 1024 := merge r14336to14848 r14848to15360

private theorem r15360to16384 : Segment valid 15360 1024 := merge r15360to15872 r15872to16384

private theorem r16384to17408 : Segment valid 16384 1024 := merge r16384to16896 r16896to17408

private theorem r17408to18432 : Segment valid 17408 1024 := merge r17408to17920 r17920to18432

private theorem r18432to19456 : Segment valid 18432 1024 := merge r18432to18944 r18944to19456

private theorem r19456to20480 : Segment valid 19456 1024 := merge r19456to19968 r19968to20480

private theorem r20480to21261 : Segment valid 20480 781 := merge r20480to20992 r20992to21261

private theorem r0to2048 : Segment valid 0 2048 := merge r0to1024 r1024to2048

private theorem r2048to4096 : Segment valid 2048 2048 := merge r2048to3072 r3072to4096

private theorem r4096to6144 : Segment valid 4096 2048 := merge r4096to5120 r5120to6144

private theorem r6144to8192 : Segment valid 6144 2048 := merge r6144to7168 r7168to8192

private theorem r8192to10240 : Segment valid 8192 2048 := merge r8192to9216 r9216to10240

private theorem r10240to12288 : Segment valid 10240 2048 := merge r10240to11264 r11264to12288

private theorem r12288to14336 : Segment valid 12288 2048 := merge r12288to13312 r13312to14336

private theorem r14336to16384 : Segment valid 14336 2048 := merge r14336to15360 r15360to16384

private theorem r16384to18432 : Segment valid 16384 2048 := merge r16384to17408 r17408to18432

private theorem r18432to20480 : Segment valid 18432 2048 := merge r18432to19456 r19456to20480

private theorem r0to4096 : Segment valid 0 4096 := merge r0to2048 r2048to4096

private theorem r4096to8192 : Segment valid 4096 4096 := merge r4096to6144 r6144to8192

private theorem r8192to12288 : Segment valid 8192 4096 := merge r8192to10240 r10240to12288

private theorem r12288to16384 : Segment valid 12288 4096 := merge r12288to14336 r14336to16384

private theorem r16384to20480 : Segment valid 16384 4096 := merge r16384to18432 r18432to20480

private theorem r0to8192 : Segment valid 0 8192 := merge r0to4096 r4096to8192

private theorem r8192to16384 : Segment valid 8192 8192 := merge r8192to12288 r12288to16384

private theorem r16384to21261 : Segment valid 16384 4877 := merge r16384to20480 r20480to21261

private theorem r0to16384 : Segment valid 0 16384 := merge r0to8192 r8192to16384

private theorem r0to21261 : Segment valid 0 21261 := merge r0to16384 r16384to21261

theorem canonicalModel (p : Nat → Bool) : Model p (eval p) :=
  evalModel (fun i hi => r0to21261 i (Nat.zero_le _) hi) p

#print axioms canonicalModel
end MalkisRefs
