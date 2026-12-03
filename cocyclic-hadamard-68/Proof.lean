module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace BADOThird17
open Finset

/-- The bit masks 1703, 699, 100656 and 35169 give W, X, Y and Z respectively.
Bit zero indexes the zeroth circular offset. A set bit denotes a negative sign. -/
def masks : Fin 4 → Fin 4 → ℕ :=
  ![![1703,699,100656,35169], ![699,1703,35169,100656],
    ![100656,35169,1703,699], ![35169,100656,699,1703]]

def negateBlock : Fin 4 → Fin 4 → Bool :=
  ![![false,false,false,false], ![false,true,false,true],
    ![false,false,true,true], ![false,true,true,false]]

/-- The two middle block rows use the transposed circulants. -/
def entry (a b : Fin 4) (t : ZMod 17) : ℤ :=
  let t' := if a = 1 ∨ a = 2 then -t else t
  if (masks a b).testBit t'.val != negateBlock a b then -1 else 1

abbrev Index := Fin 4 × ZMod 17

/-- The block index comes first. The cyclic offset in an untransposed block is column minus row. -/
def H : Matrix Index Index ℤ := fun i j => entry i.1 j.1 (j.2-i.2)

theorem sign_entries (i j : Index) : H i j = 1 ∨ H i j = -1 := by
  change (if _ then (-1:ℤ) else 1) = 1 ∨ (if _ then (-1:ℤ) else 1) = -1
  split <;> simp <;> exact Classical.em _

private def anchored (a b : Fin 4) (t : ZMod 17) : ℤ :=
  ∑ c : Fin 4, ∑ j : ZMod 17, entry a c j * entry b c (j-t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_anchors (a b : Fin 4) :
    ∀ t : ZMod 17, anchored a b t = if a=b ∧ t=0 then 68 else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Cyclic translation reduces the full 68 × 68 row Gram computation to 272 anchored cases. -/
theorem gram_entry (a b : Fin 4) (r s : ZMod 17) :
    (H * H.transpose) (a,r) (b,s) = if a=b ∧ s-r=0 then 68 else 0 := by
  rw [← checked_anchors a b (s-r), Matrix.mul_apply, Fintype.sum_prod_type]
  unfold anchored
  apply sum_congr rfl
  intro c _
  let f (j : ZMod 17) := entry a c j * entry b c (j-(s-r))
  have move := Equiv.sum_comp (Equiv.subRight r) f
  simpa [f, H, sub_sub_sub_cancel_right] using move

/-- The concrete third-form array has sixty-eight orthogonal binary rows of squared norm 68. -/
theorem hadamard_gram : H * H.transpose = (68:ℤ) • (1 : Matrix Index Index ℤ) := by
  ext ⟨a,r⟩ ⟨b,s⟩
  rw [gram_entry]
  by_cases hab : a=b <;> by_cases hrs : r=s <;>
    simp [hab,hrs,sub_eq_zero,eq_comm]

#print axioms sign_entries
#print axioms hadamard_gram
end BADOThird17
