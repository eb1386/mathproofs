import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Fin

/-! Finite support and phase lemmas for the EA count.
    The scalar subgroup argument and reduction to coefficient comparison are written. -/
namespace BclEq

def bit {m : ℕ} (w : ℕ) (u : Fin m) := w.testBit u.val = true

instance {m : ℕ} (w : ℕ) (u : Fin m) : Decidable (bit w u) :=
  inferInstanceAs (Decidable (_ = true))

def compatible (w : Fin 16) (i : Fin 4) : Prop :=
  ∀ u v : Fin 4, v ≠ u → v ≠ u - 2 * i →
    (bit w.val u ∧ bit w.val v ↔ bit w.val (u - i) ∧ bit w.val (v + i))

instance (w : Fin 16) (i : Fin 4) : Decidable (compatible w i) := by
  unfold compatible
  infer_instance

theorem fourSupports :
    ∀ (i : Fin 4) (w : Fin 16), (i = 1 ∨ i = 3) → w ≠ 0 → compatible w i →
    w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 5 ∨ w = 10 ∨ w = 15 := by
  decide +kernel

theorem threeForbidden :
    ∀ (i : Fin 3) (u v : Fin 3), i ≠ 0 → u ≠ v → v = u - i ∨ u = v - i := by
  decide +kernel

def frob7 (j : Fin 7) : Prop := j = 1 ∨ j = 2 ∨ j = 4
def frob15 (j : Fin 15) : Prop := j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8

instance (j : Fin 7) : Decidable (frob7 j) := by unfold frob7; infer_instance
instance (j : Fin 15) : Decidable (frob15 j) := by unfold frob15; infer_instance

theorem phaseOrbits7 :
    ∀ j : Fin 7, j ≠ 0 → (frob7 j ↔ ¬frob7 (-j)) := by decide +kernel

theorem phaseOrbits15 :
    ∀ j : Fin 15, j.val.Coprime 15 → (frob15 j ↔ ¬frob15 (-j)) := by decide +kernel

theorem twoTermContradiction :
    ∀ j q : Fin 15, j.val.Coprime 15 → (q = 2 ∨ q = 8) → (1+q)*j ≠ 0 := by
  decide +kernel

/-- Double-step orders from the two period theorems, using zero for failure
    of APN on the first step. The four-layer multiplier is 6t-1 modulo 15. -/
def orderThree (t : ℕ) : ℕ :=
  match 4*t % 7 with
  | 0 => 7
  | 1 => 0
  | 2 => 1
  | _ => 3

def orderFour (t : ℕ) : ℕ :=
  match (6*t+14) % 15 with
  | 2 | 8 => 6
  | 11 | 14 => 15
  | _ => 0

/-- If the orders agree then both chains stop and the phases of the new
    ratios have order 1 and 3 respectively. -/
theorem jointSeparation :
    ∀ t : Fin 35, orderThree t.val = orderFour t.val →
      orderThree t.val = 0 ∧ (4*t.val+6)%7 = 0 ∧ (6*t.val+14)%15 = 5 := by
  decide +kernel

#print axioms fourSupports
#print axioms threeForbidden
#print axioms phaseOrbits7
#print axioms phaseOrbits15
#print axioms twoTermContradiction
#print axioms jointSeparation

end BclEq
