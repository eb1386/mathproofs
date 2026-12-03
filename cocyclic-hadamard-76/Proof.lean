module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
@[expose] public section

namespace Cocyclic76Witness
open Finset

/-- The four 19-bit masks are in W, X, Y, Z order; set bits denote minus signs. -/
def masks : Fin 4 → Fin 4 → ℕ :=
  ![![6891,6891,19591,19589], ![6891,6891,19589,19591],
    ![19591,19589,6891,6891], ![19589,19591,6891,6891]]

def negateBlock : Fin 4 → Fin 4 → Bool :=
  ![![false,false,false,false], ![false,true,false,true],
    ![false,true,true,false], ![false,false,true,true]]

/-- The two lower block rows of an Ito matrix use transposed circulants. -/
def entry (a b : Fin 4) (t : ZMod 19) : ℤ :=
  let t' := if a = 2 ∨ a = 3 then -t else t
  if (masks a b).testBit t'.val != negateBlock a b then -1 else 1

abbrev Index := Fin 4 × ZMod 19

/-- The block index comes first. The cyclic offset in an untransposed block is column minus row. -/
def H : Matrix Index Index ℤ := fun i j => entry i.1 j.1 (j.2-i.2)

theorem sign_entries (i j : Index) : H i j = 1 ∨ H i j = -1 := by
  change (if _ then (-1:ℤ) else 1) = 1 ∨ (if _ then (-1:ℤ) else 1) = -1
  split <;> simp <;> exact Classical.em _

private def anchored (a b : Fin 4) (t : ZMod 19) : ℤ :=
  ∑ c : Fin 4, ∑ j : ZMod 19, entry a c j * entry b c (j-t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_anchors (a b : Fin 4) :
    ∀ t : ZMod 19, anchored a b t = if a=b ∧ t=0 then 76 else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Cyclic translation reduces the full 76 × 76 row Gram computation to 304 anchored cases. -/
theorem gram_entry (a b : Fin 4) (r s : ZMod 19) :
    (H * H.transpose) (a,r) (b,s) = if a=b ∧ s-r=0 then 76 else 0 := by
  rw [← checked_anchors a b (s-r), Matrix.mul_apply, Fintype.sum_prod_type]
  unfold anchored
  apply sum_congr rfl
  intro c _
  let f (j : ZMod 19) := entry a c j * entry b c (j-(s-r))
  have move := Equiv.sum_comp (Equiv.subRight r) f
  simpa [f, H, sub_sub_sub_cancel_right] using move

/-- The explicit Ito array has 76 orthogonal sign rows of squared norm 76. -/
theorem hadamard_gram : H * H.transpose = (76:ℤ) • (1 : Matrix Index Index ℤ) := by
  ext ⟨a,r⟩ ⟨b,s⟩
  rw [gram_entry]
  by_cases hab : a=b <;> by_cases hrs : r=s <;>
    simp [hab,hrs,sub_eq_zero,eq_comm]

def rowBlock : Fin 4 ≃ Fin 4 where
  toFun := ![0,1,3,2]
  invFun := ![0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def colBlock : Fin 4 ≃ Fin 4 where
  toFun := ![1,0,2,3]
  invFun := ![1,0,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def rowSign : Fin 4 → ℤ := ![1,-1,1,-1]
def rowShift : Fin 4 → ZMod 19 := ![0,0,12,12]
def colShift : Fin 4 → ZMod 19 := ![12,12,0,0]

def relabel (f : Fin 4 ≃ Fin 4) (offset : Fin 4 → ZMod 19) : Index ≃ Index where
  toFun x := (f x.1,x.2 + offset x.1)
  invFun x := (f.symm x.1,x.2 - offset (f.symm x.1))
  left_inv := by rintro ⟨a,t⟩; simp
  right_inv := by rintro ⟨a,t⟩; simp

theorem row_sign_allowed (a : Fin 4) : rowSign a=1 ∨ rowSign a= -1 := by
  fin_cases a <;> decide

private theorem checked_duality (a b : Fin 4) : ∀ d : ZMod 19,
    entry b a (-d) = rowSign a * entry (rowBlock a) (colBlock b) (d + colShift b - rowShift a) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Explicit signed row and column permutations take H to its transpose. -/
theorem transpose_equivalence (i j : Index) :
    H.transpose i j = rowSign i.1 * H (relabel rowBlock rowShift i) (relabel colBlock colShift j) := by
  change entry j.1 i.1 (i.2-j.2) = rowSign i.1 * entry (rowBlock i.1) (colBlock j.1)
    ((j.2 + colShift j.1) - (i.2 + rowShift i.1))
  have offset : (j.2 + colShift j.1) - (i.2 + rowShift i.1) =
      (j.2-i.2) + colShift j.1 - rowShift i.1 := by abel
  rw [offset]
  simpa only [neg_sub] using checked_duality i.1 j.1 (j.2-i.2)

#print axioms sign_entries
#print axioms hadamard_gram
#print axioms row_sign_allowed
#print axioms transpose_equivalence
end Cocyclic76Witness
