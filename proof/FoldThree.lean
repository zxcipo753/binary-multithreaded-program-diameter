import Mathlib.Tactic

/-! Simultaneous finite coverage of the three-controller counter lookups.
An outside event either leaves both counters unchanged or adds one to one
counter. Keeping one extra imbalance layer covers all three queries at once. -/
namespace MalkisCounters

def clip (cut x : Nat) := if x ≤ cut then x else cut + (x-cut)%2

def fold (cut u d : Nat) : Nat × Nat :=
  let minority := min (min u d) 3
  (minority+clip cut (u-d),minority+clip cut (d-u))

theorem clip_zero (k : Nat) : clip k 0 = 0 := by simp [clip]
theorem major (k m h : Nat) :
    fold k (m+h) m = (min m 3+clip k h,min m 3) := by
  simp [fold,clip_zero,Nat.sub_eq_zero_of_le (Nat.le_add_right m h)]
theorem minor (k m h : Nat) :
    fold k m (m+h) = (min m 3,min m 3+clip k h) := by
  simp [fold,clip_zero,Nat.sub_eq_zero_of_le (Nat.le_add_right m h)]

theorem unchanged (h : Nat) : clip 5 (clip 6 h) = clip 5 h := by
  simp only [clip]; split_ifs <;> omega
theorem increment (h : Nat) : clip 5 (clip 6 h+1) = clip 5 (h+1) := by
  simp only [clip]; split_ifs <;> omega
theorem decrement (h : Nat) : clip 5 (clip 6 h-1) = clip 5 (h-1) := by
  simp only [clip]; split_ifs <;> omega
theorem positive {h} (hp : 0<h) : 0<clip 6 h := by
  simp only [clip]; split <;> omega
theorem capSucc (m : Nat) : min (min m 3+1) 3 = min (m+1) 3 := by omega

def QueriesAgree (u d a b : Nat) : Prop :=
  fold 5 a b = fold 5 u d ∧ fold 5 (a+1) b = fold 5 (u+1) d ∧
  fold 5 a (b+1) = fold 5 u (d+1)

theorem major_queries (m h : Nat) :
    QueriesAgree (m+h) m (min m 3+clip 6 h) (min m 3) := by
  constructor
  · simp [major,unchanged]
  constructor
  · simp [Nat.add_assoc,major,increment]
  · cases h with
    | zero =>
      simp [clip_zero,minor]
    | succ h =>
      have hp : 0 < clip 6 (h+1) := positive (by omega)
      have a : min m 3 + clip 6 (h+1) = (min m 3+1)+(clip 6 (h+1)-1) := by rw [Nat.add_assoc]; congr 1; omega
      have b : m+(h+1) = (m+1)+h := by omega
      rw [a,b,major,major,capSucc,decrement,Nat.add_sub_cancel]

theorem swap (k u d : Nat) : fold k d u = (fold k u d).swap := by
  simp [fold,Nat.min_comm]
theorem swap_queries {u d a b} (h : QueriesAgree u d a b) : QueriesAgree d u b a := by
  obtain ⟨x,y,z⟩ := h
  exact ⟨by simpa only [←swap] using congrArg Prod.swap x,
         by simpa only [←swap] using congrArg Prod.swap z,
         by simpa only [←swap] using congrArg Prod.swap y⟩

theorem representative (u d : Nat) :
    QueriesAgree u d (fold 6 u d).1 (fold 6 u d).2 := by
  rcases le_total d u with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [major] using major_queries d k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [minor] using swap_queries (major_queries u k)

theorem covers (u d : Nat) :
    ∃ m ≤ 3, ∃ h ≤ 7,
      QueriesAgree u d (m+h) m ∨ QueriesAgree u d m (m+h) := by
  have C := representative u d
  have bound (x) : clip 6 x ≤ 7 := by simp only [clip]; split <;> omega
  rcases le_total d u with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨min d 3, Nat.min_le_right _ _, clip 6 k, bound _, Or.inl (by simpa only [major] using C)⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨min u 3, Nat.min_le_right _ _, clip 6 k, bound _, Or.inr (by simpa only [minor] using C)⟩

#print axioms covers
end MalkisCounters
