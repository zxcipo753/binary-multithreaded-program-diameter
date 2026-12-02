import Mathlib.Tactic

/-! Exact symbolic support of monotone rule sets, and parallel testing of
minimal programs. Lane j in a natural number represents program M[j]. -/
namespace MalkisLanes

inductive Family where
  | none
  | unit
  | node (idx : Nat) (low high : Family)

def terms : Family → List Nat
  | .none => []
  | .unit => [0]
  | .node v l h => terms l ++ (terms h).map (fun p => p ||| 2^v)

def satisfies (p : Nat) : Family → Bool
  | .none => false
  | .unit => true
  | .node v l h => satisfies p l || (p.testBit v && satisfies p h)

def Below (p q : Nat) := ∀ i, p.testBit i=true → q.testBit i=true

theorem below_add {p q v} : Below (p ||| 2^v) q ↔ Below p q ∧ q.testBit v=true := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by simp [hi]), h v (by simp)⟩
  · rintro ⟨below,bit⟩ i hi
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
    rcases hi with hi|rfl
    · exact below i hi
    · exact bit

theorem exactTerms (p : Nat) (r : Family) :
    satisfies p r=true ↔ ∃ q∈terms r, Below q p := by
  induction r with
  | none => simp [satisfies,terms]
  | unit => simp [satisfies,terms,Below]
  | node j a b ha hb =>
    simp only [satisfies,Bool.or_eq_true,Bool.and_eq_true,ha,hb,terms,List.mem_append,
      List.mem_map]
    constructor
    · rintro (⟨q,mem,below⟩|⟨v,⟨q,mem,below⟩⟩)
      · exact ⟨q,.inl mem,below⟩
      · exact ⟨_,.inr ⟨q,mem,rfl⟩,below_add.mpr ⟨below,v⟩⟩
    · rintro ⟨q,(mem|⟨x,mem,rfl⟩),below⟩
      · exact .inl ⟨q,mem,below⟩
      · obtain ⟨hb,bit⟩ := below_add.mp below
        exact .inr ⟨bit,x,mem,hb⟩

def packet (unit : Nat) (planes : Nat → Nat) : Family → Nat
  | .none => 0
  | .unit => unit
  | .node v l h => packet unit planes l ||| (planes v &&& packet unit planes h)

theorem packet_exact {unit planes p j} (active : unit.testBit j=true)
    (bits : ∀ v, (planes v : Nat).testBit j=p.testBit v) (r : Family) :
    (packet unit planes r).testBit j = satisfies p r := by
  induction r with
  | none => simp [packet,satisfies]
  | unit => exact active
  | node v l h hl hh => simp [packet,satisfies,hl,hh,bits]

/-- For an arbitrary monotone conclusion, testing the listed minimal masks
suffices if their bit positions are covered. The hypotheses allow any
independently generated lane table. -/
theorem extend_to_all {r : Family} {M : Nat → Nat} {unit flags conclusion : Nat}
    {C : Nat → Prop} (mon : ∀ p q, Below p q → C p → C q)
    (present : ∀ q∈terms r, ∃ j, unit.testBit j=true ∧ M j=q)
    (source : ∀ j, unit.testBit j=true → flags.testBit j=satisfies (M j) r)
    (sound : ∀ j, unit.testBit j=true → conclusion.testBit j=true → C (M j))
    (implication : flags &&& conclusion = flags) :
    ∀ p, satisfies p r=true → C p := by
  intro p hp
  obtain ⟨q,mem,le⟩ := (exactTerms p r).mp hp
  obtain ⟨j,active,rfl⟩ := present q mem
  have sourceOK : flags.testBit j=true := (source j active).trans
    ((exactTerms _ r).mpr ⟨_,mem,fun _ => id⟩)
  have both := congrArg (fun t : Nat => t.testBit j) implication
  simp only [Nat.testBit_and,sourceOK,Bool.true_and] at both
  exact mon _ _ le (sound j active both)

#print axioms extend_to_all
end MalkisLanes
