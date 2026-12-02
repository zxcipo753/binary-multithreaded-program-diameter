import SeedRows

namespace MalkisFastSeed
open MalkisSeedRows MalkisTrace MalkisFlux MalkisMonotone MalkisPermute
open MalkisData MalkisPackets MalkisMasks MalkisEncoding MalkisPoolReduction

structure Part (i : I) where
  pattern : Nat
  bits : Nat
  sound : ∀ j<nPrograms, bits.testBit j=true → ∀ k<12, pattern.testBit k=true →
    (baseVal (12*i.val+k)).testBit j=true

def nonePart (i : I) : Part i := ⟨0,pool,by simp⟩
def onePart (i : I) (k : Nat) : Part i :=
  ⟨2^k,baseVal (12*i.val+k),by
    intro j _ on t _ bit
    have eq : k=t := by simpa [Nat.testBit_two_pow,eq_comm] using bit
    exact eq ▸ on⟩
def more {i} (a b : Part i) : Part i :=
  ⟨a.pattern ||| b.pattern,a.bits &&& b.bits,by
    intro j hj on t ht bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at on
    simp only [Nat.testBit_or,Bool.or_eq_true] at bit
    exact bit.elim (a.sound j hj on.1 t ht) (b.sound j hj on.2 t ht)⟩

def chunk (p : Nat) (i : I) := (p >>> (12*i.val)) % 2^12
abbrev Parts := (i : I) → Nat → Part i
private theorem fields : ∀ (i a : I) (e : Edge), e.1≠e.2 →
    12*a.val+(idx i e)%12=idx a e := by decide

theorem permissible {j} (hj : j<nPrograms) (π : Equiv.Perm I) (p : Mask) (parts : ∀ i, Part i)
    (good : ∀ i, (parts i).pattern=chunk p.val (π i))
    (bits : ∀ i, (parts i).bits.testBit j=true) : Extends (permuted π (rules p)) (P j) := by
  intro i e rule
  obtain ⟨ne,yes⟩ := rule
  have less : idx i e%12<12 := Nat.mod_lt _ (by decide)
  have need : (parts i).pattern.testBit (idx i e%12)=true := by
    rw [good]
    unfold chunk
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,fields i (π i) e ne]
    simpa [less] using yes
  have raw := (parts i).sound j hj (bits i) _ less need
  rw [fields i i e ne,MalkisPlanes.column _ j hj] at raw
  exact ⟨ne,raw⟩

def rowWord (k i data : Nat) := (data >>> (i* MalkisCatalog.width k)) % 2^(MalkisCatalog.width k)
theorem rowWord_eq (k i data : Nat) : rowWord k i data=MalkisCatalog.row k i data := by
  induction i generalizing data with
  | zero => simp [rowWord,MalkisCatalog.row]
  | succ i ih =>
    rw [MalkisCatalog.row,← ih]
    simp only [rowWord,Nat.succ_mul,Nat.add_comm (i*_ ) _,Nat.shiftRight_add]

def candidate (table : Parts) (b : MalkisPositive.VerifiedBlock) (i : Nat) (hi : i<b.size)
    (π : Equiv.Perm I) (q : Target) : Cover q :=
  let r := rowWord b.steps i b.data
  let p := MalkisCatalog.program r
  let part := fun a => table a (chunk p.val (π a))
  if eq : label r π=q then
    if good : ∀ a, (part a).pattern=chunk p.val (π a) then
      ⟨(part 0).bits &&& (part 1).bits &&& (part 2).bits,by
        intro j hj on
        simp only [Nat.testBit_and,Bool.and_eq_true] at on
        have allBits (a : I) : (part a).bits.testBit j=true := by
          fin_cases a
          · exact on.1.1
          · exact on.1.2
          · exact on.2
        have old : MalkisCatalog.certified r := by
          dsimp [r]; rw [rowWord_eq]; exact MalkisPositive.all_paths b i hi
        subst q
        have round : ∀ s : Config, MalkisTapes.cfg (MalkisTapes.packState s)=s := by decide
        unfold Hits label
        rw [round]
        exact transfer π (permissible hj π p part good allBits) old⟩
    else empty q
  else empty q

end MalkisFastSeed
