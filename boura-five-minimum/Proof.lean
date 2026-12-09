module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
@[expose] public section

namespace FiveBitDifferenceRows

abbrev Word := Fin 32

def first (x : Word) : Word :=
  (#[0,1,3,4,2,6,7,5] : Array Word).getD x.val x

def second (x : Word) : Word :=
  (#[1,0,2,5,3,7,6,4] : Array Word).getD x.val x

/-- The number of inputs having the prescribed labeled input and output differences. -/
def ddt (f : Word → Word) (a b : Word) : ℕ :=
  (Finset.univ.filter fun x => f (x ^^^ a) ^^^ f x = b).card

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem equal_tables : ddt first = ddt second := by
  exact funext₂ (by decide +kernel : ∀ a b, ddt first a b = ddt second a b)

/-- More than half of the inputs give output difference a in row a. -/
theorem diagonal_majority : ∀ a : Word, 16 < ddt first a a := by decide +kernel

theorem rows_distinct : Function.Injective (ddt first) := by
  have off : ∀ a b : Word, a ≠ b → ddt first a b ≤ 16 := by
    decide +kernel
  intro a b eq
  by_contra ne
  exact (Nat.not_lt_of_ge (off b a (Ne.symm ne))) ((congrFun eq a) ▸ diagonal_majority a)

theorem no_translation : ¬∃ c d : Word, ∀ x, second x = first (x ^^^ c) ^^^ d := by
  rintro ⟨c,d,h⟩
  have diff : ∀ c d : Word, ∃ x, second x ≠ first (x ^^^ c) ^^^ d := by decide +kernel
  obtain ⟨x, hx⟩ := diff c d
  exact hx (h x)

theorem counterexample :
    ∃ F G : Equiv.Perm Word, Function.Injective (ddt F) ∧ ddt F = ddt G ∧
      ¬∃ c d : Word, ∀ x, G x = F (x ^^^ c) ^^^ d := by
  have bij (f : Word → Word) (inj : ∀ a b, f a = f b → a = b) : Function.Bijective f :=
    (Finite.injective_iff_bijective).mp (fun {_ _} h => inj _ _ h)
  let F := Equiv.ofBijective first (bij first (by decide +kernel))
  let G := Equiv.ofBijective second (bij second (by decide +kernel))
  exact ⟨F,G,rows_distinct,equal_tables,no_translation⟩

#print axioms equal_tables
#print axioms diagonal_majority
#print axioms rows_distinct
#print axioms no_translation
#print axioms counterexample

end FiveBitDifferenceRows
