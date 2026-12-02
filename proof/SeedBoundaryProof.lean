import SeedRows
import StaticReader
import LaneFrontier

namespace MalkisSeedRows
open MalkisData MalkisPackets MalkisTrace MalkisGrid MalkisPositiveGrid MalkisLaneImp
open MalkisPoolReduction MalkisTapes MalkisLaneFrontier
noncomputable def flags (u d : Nat) (s : Config) (v : Bool) :=
  MalkisStatic.read baseVal (cellRoot u d s v)
theorem flags_iff (j : Nat) (hj : j<nPrograms) (u d : Nat) (s : Config) (v : Bool) :
    (flags u d s v).testBit j=true ↔ positive (P j) (u,d) s v := by
  unfold flags
  rw [MalkisStatic.agrees,MalkisPlanes.base_lane j hj]
  unfold positive P
  rw [mask_rules]
  rfl

noncomputable def inherited (u d : Nat) (s : Config) : Nat :=
  (if 0<u ∧ 0<d then flags (u-1) (d-1) s false else 0) |||
  (if 0<u ∧ s.1=true then flags (u-1) d (false,s.2) false else 0) |||
  (if 0<d ∧ s.1=false then flags u (d-1) (true,s.2) false else 0)

private theorem from_if {c : Prop} [Decidable c] {a j : Nat} (h : (if c then a else 0).testBit j=true) :
    c ∧ a.testBit j=true := by by_cases eq : c <;> simp_all

theorem boundary {u d s j} (hj : j<nPrograms) (h : Frontier (P j) u d s) :
    (inherited u d s).testBit j=false := by
  apply Bool.eq_false_iff.mpr
  intro bit
  simp only [inherited,Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with (a|a)|a
  · obtain ⟨⟨hu,hd⟩,yes⟩ := from_if a
    exact h.1 hu hd ((flags_iff j hj ..).mp yes)
  · obtain ⟨⟨hu,shared⟩,yes⟩ := from_if a
    exact h.2.1 hu shared ((flags_iff j hj ..).mp yes)
  · obtain ⟨⟨hd,shared⟩,yes⟩ := from_if a
    exact h.2.2 hd shared ((flags_iff j hj ..).mp yes)

abbrev SeedAt (q : Target) := ∀ j<nPrograms,
    Frontier (P j) q.1 q.2.1 (cfg q.2.2.1) →
    positive (P j) (q.1,q.2.1) (cfg q.2.2.1) q.2.2.2 → Hits q j

theorem certify (q : Target) (c : Cover q)
    (test : flags q.1 q.2.1 (cfg q.2.2.1) q.2.2.2 &&&
      (inherited q.1 q.2.1 (cfg q.2.2.1) ||| c.bits) =
      flags q.1 q.2.1 (cfg q.2.2.1) q.2.2.2) : SeedAt q := by
  intro j hj front has
  have src := (flags_iff j hj ..).mpr has
  have h := congrArg (fun a : Nat => a.testBit j) test
  simp only [Nat.testBit_and,Nat.testBit_or,src,boundary hj front,Bool.true_and,Bool.false_or] at h
  exact c.sound j hj h

theorem fromFinite (all : ∀ (u d : Fin 10) (s : Fin 16) (v : Bool),
    MalkisCounters.fold 5 u.val d.val=(u.val,d.val) →
    (v=true → u.val+d.val=0 ∧ (cfg s).1=false) → SeedAt (u.val,d.val,s,v)) : LaneSeeds := by
  intro j hj u d s v fold visit front has
  have bound := MalkisAnchor.fold_bound u d
  rw [fold] at bound
  have round : ∀ c : Config, cfg (packState c)=c := by decide
  have close := all ⟨u,by omega⟩ ⟨d,by omega⟩ (packState s) v fold
    (fun hv => by simpa only [round] using visit hv)
  have hv := close j hj (by simpa only [round,P] using front) (by simpa only [round,P] using has)
  simpa only [Hits,round,P] using hv

#print axioms certify
end MalkisSeedRows
