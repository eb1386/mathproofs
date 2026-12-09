module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

@[expose] public section

namespace SemibentSpan

open Finset

abbrev Vec (n : ℕ) := Fin n → ZMod 2

def dot {n : ℕ} (a b : Vec n) : ZMod 2 := ∑ i, a i * b i

theorem dot_sub {n : ℕ} (v w x : Vec n) : dot (v - w) x = dot v x - dot w x := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

/-- Coordinates of the top-degree homogeneous part of the subspace indicators.
The partition gives their zero sum, and the published degree theorem gives
a nonzero scalar pairing for every nonzero component mask. -/
def TopCoefficients {n : ℕ} (S : Finset (Vec n)) : Prop :=
  ∀ v : Vec n, v ≠ 0 → ∃ coeff : Vec n → ZMod 2,
    (∀ b, b ∉ S → coeff b = 0) ∧ ∑ b, coeff b = 0 ∧ ∑ b, coeff b * dot v b ≠ 0

theorem affine_separation {n : ℕ} {S : Finset (Vec n)} (input : TopCoefficients S)
    (v : Vec n) (hv : v ≠ 0) (c : ZMod 2) : ∃ b ∈ S, dot v b ≠ c := by
  classical
  obtain ⟨w, support, total, nonzero⟩ := input v hv
  by_contra! uniform
  apply nonzero
  calc
    ∑ b, w b * dot v b = ∑ b, w b * c := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ S
      · rw [uniform b hb]
      · rw [support b hb, zero_mul, zero_mul]
    _ = 0 := by rw [← Finset.sum_mul, total, zero_mul]

theorem cardinality {n : ℕ} (hn : 0 < n) {S : Finset (Vec n)}
    (input : TopCoefficients S) : n+1 ≤ S.card := by
  classical
  let restrict : Vec n × ZMod 2 → (S → ZMod 2) := fun p b => dot p.1 b.val + p.2
  have one_ne : (fun _ : Fin n => (1 : ZMod 2)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0, hn⟩)
  obtain ⟨b₀, hb₀, _⟩ := affine_separation input _ one_ne 0
  have hinj : Function.Injective restrict := by
    rintro ⟨v,c⟩ ⟨w,d⟩ h
    have heval (b : Vec n) (hb : b ∈ S) : dot v b + c = dot w b + d :=
      congrFun h (⟨b,hb⟩ : S)
    by_cases hvw : v = w
    · subst w
      have hcd := add_left_cancel (heval b₀ hb₀)
      exact Prod.ext rfl hcd
    · obtain ⟨b,hb,hcontra⟩ := affine_separation input (v-w) (sub_ne_zero.mpr hvw) (d-c)
      exfalso
      apply hcontra
      rw [dot_sub]
      linear_combination heval b hb
  have hb := Fintype.card_le_of_injective restrict hinj
  have hp : (2 : ℕ)^(n+1) ≤ 2^S.card := by
    simpa [Vec, Fintype.card_fun, pow_succ] using hb
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp

/-- Proposition 5.12 supplies the sets, the divisibility by four, and the
adjoint sum. Corollary 5.13's proof gives the nonvanishing projection. -/
theorem from_adjoint {n : ℕ} (hn : 0 < n) {S : Finset (Vec n)}
    {U : Type*} (adjoint : U → Vec n) (X : U → Finset (Vec n))
    (inside : ∀ u, X u ⊆ S) (divisible : ∀ u, 4 ∣ (X u).card)
    (representation : ∀ u, adjoint u = ∑ b ∈ X u, b)
    (full : ∀ v : Vec n, v ≠ 0 → ∃ u, dot v (adjoint u) ≠ 0) :
    n+1 ≤ S.card := by
  classical
  apply cardinality hn
  intro v hv
  obtain ⟨u,hu⟩ := full v hv
  let t := X u
  refine ⟨fun b => if b ∈ t then 1 else 0, ?_, ?_, ?_⟩
  · intro b hb
    simp [show b ∉ t from fun h => hb (inside u h)]
  · have h : (t.card : ZMod 2) = 0 := by
      obtain ⟨k,hk⟩ := divisible u
      change ((X u).card : ZMod 2) = 0
      rw [hk, Nat.cast_mul, show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    simpa using h
  · have hs : dot v (adjoint u) = ∑ b ∈ t, dot v b := by
      rw [representation]
      simp only [dot, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hs] at hu
    simpa [ite_mul] using hu

#print axioms affine_separation
#print axioms cardinality
#print axioms from_adjoint

end SemibentSpan
