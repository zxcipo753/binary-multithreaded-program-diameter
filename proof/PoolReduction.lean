import PoolCoverage
import MonotonePrograms

namespace MalkisPoolReduction
open MalkisPool MalkisLanes MalkisTrace MalkisMasks MalkisFlux MalkisEncoding
open MalkisMonotone MalkisPositiveGrid MalkisPackets MalkisData MalkisGrid MalkisReplace MalkisCounters

private theorem every_code : ∀ k : Fin 36, ∃ x : I × Edge, x.2.1≠x.2.2 ∧ idx x.1 x.2=k.val := by decide
theorem mask_rules (p : Mask) : mask (rules p)=p.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases low : k < 36
  · obtain ⟨⟨i,e⟩,ne,rfl⟩ := every_code ⟨k,low⟩
    apply Bool.eq_iff_iff.mpr
    rw [faithful (rules p) i e ne]
    exact ⟨fun h => h.2,fun h => ⟨ne,h⟩⟩
  · have h : 2^36 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have l : mask (rules p) < 2^36 := (encode (rules p)).isLt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l h),Nat.testBit_lt_two_pow (lt_of_lt_of_le p.isLt h)]

def atMask (i : Nat) : Mask := ⟨programAt i,by
  unfold programAt unpack
  exact lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def CoversRoot := ∀ (u d : Nat) (s : Config) (v : Bool),
  u ≤ 9 → d ≤ 9 → ∀ q∈terms (family 36 (root u d (stateIndex s) v.toNat)), listed q

theorem extends_of_below {q : Mask} {P : MalkisTrace.Program} (le : Below q (mask P)) :
    Extends (rules q) P := fun i e ⟨ne,bit⟩ => (faithful P i e ne).mp (le _ bit)

theorem pick {P : MalkisTrace.Program} {u d s v} (covers : CoversRoot) (hu : u ≤ 9) (hd : d ≤ 9)
    (h : positive P (u,d) s v) : ∃ j < nPrograms, Extends (rules (atMask j)) P ∧
        positive (rules (atMask j)) (u,d) s v := by
  obtain ⟨q,hq,small⟩ := (MalkisPositiveGrid.true_iff ..).mp h
  obtain ⟨j,hj,eq⟩ := covers _ _ _ _ hu hd q hq
  have m : (atMask j).val=q := eq
  refine ⟨j,hj,extends_of_below (m ▸ small),(MalkisPositiveGrid.true_iff ..).mpr ⟨q,hq,?_⟩⟩
  rw [mask_rules,m]
  exact fun _ => id

theorem pick_plain {P s v u d} (covers : CoversRoot) (h : plain positive P s v u d) :
    ∃ j < nPrograms, Extends (rules (atMask j)) P ∧ plain positive (rules (atMask j)) s v u d := by
  obtain ⟨a,b⟩ := MalkisAnchor.fold_bound u d
  exact pick covers a b h

theorem pick_add {P s v u d e} (covers : CoversRoot) (h : add positive P s v u d e) :
    ∃ j < nPrograms, Extends (rules (atMask j)) P ∧ add positive (rules (atMask j)) s v u d e := by
  obtain ⟨⟨a,b⟩,c,l⟩ := e
  cases a <;> cases c <;> exact pick_plain covers h

theorem repair {P u d v l e f} (covers : CoversRoot)
    (inputs : ∀ j < nPrograms, obligation positive (rules (atMask j)) u d v l e f) :
    obligation positive P u d v l e f := by
  intro h
  obtain ⟨j,hj,sub,yes⟩ := pick_add covers h
  exact conclusion_mono monotone sub (inputs j hj yes)

#print axioms repair
end MalkisPoolReduction
