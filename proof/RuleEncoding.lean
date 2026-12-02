import PumpTrace
namespace MalkisEncoding
open MalkisTrace MalkisFlux

def digit (s : State) := s.1.toNat+2*s.2.toNat
def idx (i : I) (e : Edge) :=
  12*i.val+3*digit e.1+digit e.2-(if digit e.1<digit e.2 then 1 else 0)

set_option maxRecDepth 100000 in
theorem inside : ∀ (i : I) (e : Edge), e.1≠e.2 → idx i e<36 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 700000 in
theorem unique_code : ∀ (i j : I) (e f : Edge), e.1≠e.2 → f.1≠f.2 →
    idx i e=idx j f → i=j ∧ e=f := by decide

def pack : List Nat → Nat
  | [] => 0
  | a::l => 2^a ||| pack l

theorem pack_spec (w : List Nat) (k : Nat) : (pack w).testBit k=true ↔ k∈w := by
  induction w with
  | nil => simp [pack]
  | cons a w ih =>
    simp only [pack,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    tauto

noncomputable def active (P : Program) : Finset Nat := by
  classical
  exact (Finset.univ : Finset (I × Edge)).filter (fun x => x.2.1≠x.2.2 ∧ P x.1 x.2)
  |>.image (fun x => idx x.1 x.2)

noncomputable def mask (P : Program) := pack (active P).toList

/-- Reading a bit of this mask recovers exactly the original non-loop rule. -/
theorem faithful (P : Program) (i : I) (e : Edge) (h : e.1≠e.2) :
    (mask P).testBit (idx i e)=true ↔ P i e := by
  classical
  simp only [mask,pack_spec,Finset.mem_toList,active,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,f⟩,⟨ne,yes⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := unique_code j i f e ne h eq
    exact yes
  · intro yes; exact ⟨(i,e),⟨h,yes⟩,rfl⟩

#print axioms faithful
end MalkisEncoding
