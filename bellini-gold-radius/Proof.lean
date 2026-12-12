import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel

namespace GoldRadius

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

abbrev Row := Bool × Bool

def plus (a b : Row) : Row := (a.1 ^^ b.1, a.2 ^^ b.2)

def rows (a b c : Row) : List Row :=
  [a,b,c,plus a b,plus a c,plus b c,plus (plus a b) c]

/-- For three restricted binary rows in two dimensions the dual test
    is equivalent to separation of all three nonzero column vectors. -/
theorem separatesTwoBits :
    ∀ a b c : Row,
    ((rows a b c).filter (fun u => u == (false,false))).length ≤ 1 ↔
    (a.1 || b.1 || c.1) = true ∧ (a.2 || b.2 || c.2) = true ∧
    ((a.1 ^^ a.2) || (b.1 ^^ b.2) || (c.1 ^^ c.2)) = true := by
  intro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Two intersecting binary lines recover all seven points of their plane. -/
theorem joinLines (a b c z : V) :
    (z = a ∨ z = b ∨ z = a+b ∨ z = c ∨ z = a+c ∨ z = b+c ∨ z = a+b+c) ↔
    (z = a ∨ z = b ∨ z = a+b) ∨ (z = a ∨ z = c ∨ z = a+c) ∨
    ∃ y, (y = a ∨ y = b ∨ y = a+b) ∧ z = c+y := by
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr ⟨b, Or.inr (Or.inl rfl), add_comm _ _⟩)
    · exact Or.inr (Or.inr ⟨a+b, Or.inr (Or.inr rfl), add_comm _ _⟩)
  · rintro (h|h|⟨y,h,rfl⟩)
    · rcases h with h|h|h <;> simp [h]
    · rcases h with h|h|h <;> simp [h]
    · rw [add_comm c y]
      rcases h with h|h|h <;> simp [h]

/-- A derivative table on the image of f is well-defined whenever the
    kernel of f is killed by all auxiliary coordinates. -/
theorem derivativeTable {Z : Type*} [AddCommGroup Z] (f : V →+ W) (g : V →+ Z)
    (h : ∀ x, f x = 0 → g x = 0) (x y : V) (e : f x = f y) :
    g x = g y := by
  have hz := h (x-y) (by rw [map_sub, e, sub_self])
  rwa [map_sub, sub_eq_zero] at hz

/-- Binary input derivative of a quadratic Gold power. -/
theorem polarGold {K : Type*} [CommRing K] (p x xp pp : K)
    (two : ∀ y : K, y+y=0) :
    (x+p)*(xp+pp) + x*xp + p*pp = x*pp + p*xp := by
  rw [add_mul, mul_add, mul_add]
  calc
    _ = x*pp + p*xp + (x*xp + x*xp) + (p*pp + p*pp) := by abel
    _ = _ := by rw [two, two, add_zero, add_zero]

/-- Pointed subspaces, orbit weights and incidence multiplicity. -/
theorem incidence :
    3 * (511 * 510 / 6) * 341 = 7 * 6347715 ∧
    25 * 1705 + 1849 * 3410 = 6347715 ∧
    1023 * 1022 * 1020 = 168 * 6347715 ∧
    7 * 6347715 = 1023 * (511 * 510 / 6) := by decide

#print axioms separatesTwoBits
#print axioms joinLines
#print axioms derivativeTable
#print axioms polarGold
#print axioms incidence

end GoldRadius
