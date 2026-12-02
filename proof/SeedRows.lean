import ControllerPermutations
import CheckedShortPaths
import CertifiedPlanes
import PoolReduction

namespace MalkisSeedRows
open MalkisData MalkisPackets MalkisTrace MalkisFlux MalkisEncoding MalkisMasks
open MalkisPositive MalkisCatalog MalkisTapes MalkisFrontier MalkisPoolReduction
open MalkisPermute MalkisMonotone MalkisPositiveGrid MalkisGrid
abbrev Target := Nat × Nat × Fin 16 × Bool
def P (j : Nat) := rules (atMask j)
def Hits (q : Target) (j : Nat) := ShortAt (P j) (cfg q.2.2.1) q.1 q.2.1 q.2.2.2

structure Cover (q : Target) where
  bits : Nat
  sound : ∀ j<nPrograms, bits.testBit j=true → Hits q j

def empty (q : Target) : Cover q := ⟨0,by simp⟩
def union {q} (c d : Cover q) : Cover q :=
  ⟨c.bits ||| d.bits,by
    intro j hj h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · exact c.sound j hj a
    · exact d.sound j hj b⟩

def restrict : Nat → (Nat → Bool) → Nat
  | 0,_ => pool
  | n+1,need => if need n then restrict n need &&& baseVal n else restrict n need

theorem enabled {n j : Nat} {need : Nat → Bool} (bit : (restrict n need).testBit j=true)
    {k : Nat} (small : k<n) (req : need k=true) : (baseVal k).testBit j=true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : need n=true
    · simp only [restrict,h,if_true,Nat.testBit_and,Bool.and_eq_true] at bit
      rcases Nat.lt_succ_iff_lt_or_eq.mp small with lt|rfl
      · exact ih bit.1 lt req
      · exact bit.2
    · simp only [restrict,h,Bool.false_eq_true,if_false] at bit
      have ne : k≠n := fun eq => h (eq ▸ req)
      exact ih bit (by omega) req

def need (π : Equiv.Perm I) (p k : Nat) :=
  p.testBit (12*(π (Fin.ofNat 3 (k/12))).val + k%12)
private theorem fields : ∀ (i a : I) (e : Edge), e.1≠e.2 →
    Fin.ofNat 3 (idx i e/12)=i ∧ 12*a.val+(idx i e)%12=idx a e := by decide

theorem allowed {j : Nat} (hj : j<nPrograms) (π : Equiv.Perm I) (p : Mask)
    (h : (restrict 36 (need π p.val)).testBit j=true) : Extends (permuted π (rules p)) (P j) := by
  intro i e rule
  obtain ⟨ne,yes⟩ := rule
  obtain ⟨q,r⟩ := fields i (π i) e ne
  have req : need π p.val (idx i e)=true := by
    unfold need
    rw [q,r]
    exact yes
  have bit := enabled h (inside i e ne) req
  exact ⟨ne,(MalkisPlanes.column _ j hj) ▸ bit⟩

private theorem roundTrip : ∀ s : Config, cfg (packState s)=s := by decide

def label (r : Nat) (π : Equiv.Perm I) : Target :=
  (up r,down r,packState (state π (cfg (target r))),mark r)

def fromTape (b : VerifiedBlock) (i : Nat) (hi : i<b.size) (π : Equiv.Perm I) (q : Target) : Cover q :=
  let r := row b.steps i b.data
  if eq : label r π=q then
    ⟨restrict 36 (need π (program r).val),by
      intro j hj h
      subst q
      unfold Hits label
      rw [roundTrip]
      exact transfer π (allowed hj π _ h) (all_paths b i hi)⟩
  else empty q

def perm (k : Nat) : Equiv.Perm I :=
  let a := Equiv.swap (0:I) 1
  let b := Equiv.swap (1:I) 2
  match k with
  | 0 => Equiv.refl _
  | 1 => b
  | 2 => a
  | 3 => a.trans b
  | 4 => b.trans a
  | _ => Equiv.swap (0:I) 2

def stored (q : Target) (code : Nat) : Cover q :=
  let block := code/192
  if h : block<catalogue.size then
    let b := catalogue[block]
    let i := (code/8)%24
    if hi : i<b.size then fromTape b i hi (perm (code%8)) q else empty q
  else empty q

def group (q : Target) : Nat → Nat → Cover q
  | 0,_ => empty q
  | n+1,data => union (stored q (data%131072)) (group q n (data/131072))

#print axioms fromTape
end MalkisSeedRows
