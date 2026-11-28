module

public import Mathlib

@[expose] public section

namespace NakamotoOzekiProjective
open Finset

/-- A finite union bound with denominators cleared yields a simultaneous good outcome. -/
theorem good_outcome {Ω F : Type*} [Fintype Ω] [DecidableEq Ω]
    (faces : Finset F) (bad : F → Finset Ω) (a b : ℕ)
    (hm : ∀ f ∈ faces, (bad f).card * b ≤ Fintype.card Ω * a)
    (hsmall : faces.card * a < b) (hΩ : 0 < Fintype.card Ω) :
    ∃ ω : Ω, ∀ f ∈ faces, ω ∉ bad f := by
  classical
  by_contra! hcover
  have hall : faces.biUnion bad = univ := by
    ext ω
    simpa using hcover ω
  have hbound : (faces.biUnion bad).card * b ≤
      Fintype.card Ω * (faces.card * a) := calc
    _ ≤ (∑ f ∈ faces, (bad f).card) * b :=
      Nat.mul_le_mul_right b card_biUnion_le
    _ = ∑ f ∈ faces, (bad f).card * b := sum_mul _ _ _
    _ ≤ ∑ _f ∈ faces, Fintype.card Ω * a :=
      sum_le_sum hm
    _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [hall, card_univ] at hbound
  exact (Nat.not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_left hsmall hΩ)

/-- Abstract last step of the coloring construction, without a surface hypothesis. -/
theorem color_from_single_edge {V : Type*} (G : SimpleGraph V) (S : Set V)
    (u : V) (hu : u ∈ S) (b : V → Bool)
    (hoff : ∀ x y, x ∉ S → y ∉ S → G.Adj x y → b x ≠ b y)
    (hone : ∀ x y, x ∈ S → y ∈ S → G.Adj x y → x = u ∨ y = u) :
    ∃ c : V → Fin 4, (∀ x y, G.Adj x y → c x ≠ c y) ∧
      (∀ x, c x = 3 ↔ x = u) ∧ (∀ x, c x = 2 ↔ x ∈ S ∧ x ≠ u) := by
  classical
  let c : V → Fin 4 := fun x =>
    if x = u then 3 else if x ∈ S then 2 else if b x then 1 else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x y hxy
    have hne := hxy.ne
    by_cases hxu : x = u <;> by_cases hyu : y = u <;>
      by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S <;>
      cases hx : b x <;> cases hy : b y <;>
      simp_all [c] <;> grind
  · intro x
    by_cases hxu : x = u <;> by_cases hxs : x ∈ S <;>
      cases hx : b x <;> simp_all [c]
  · intro x
    by_cases hxu : x = u <;> by_cases hxs : x ∈ S <;>
      cases hx : b x <;> simp_all [c]

#print axioms good_outcome
#print axioms color_from_single_edge

/-- A forbidden record prescribes radii at two distinct cover sets. -/
structure Forbidden (I A : Type*) where
  first : I
  second : I
  distinct : first ≠ second
  firstValue : A
  secondValue : A
  deriving DecidableEq

noncomputable def Forbidden.outcomes {I A : Type*} [Fintype I] [Fintype A]
    (t : Forbidden I A) : Finset (I → A) := by
  classical
  exact Fintype.piFinset (fun k =>
    if k = t.first then {t.firstValue} else if k = t.second then {t.secondValue} else univ)

theorem Forbidden.mem_outcomes {I A : Type*} [Fintype I] [Fintype A]
    (t : Forbidden I A) (h : I → A) :
    h ∈ t.outcomes ↔ h t.first = t.firstValue ∧ h t.second = t.secondValue := by
  classical
  rw [Forbidden.outcomes, Fintype.mem_piFinset]
  constructor
  · intro hall
    exact ⟨by simpa using hall t.first, by simpa [Ne.symm t.distinct] using hall t.second⟩
  · rintro ⟨ha,hb⟩ k
    by_cases hk : k = t.first
    · subst k
      simpa using ha
    · by_cases hl : k = t.second
      · subst k
        simpa [hk] using hb
      · simp [hk, hl]

/-- Counting independent coordinates of a finite uniform assignment. -/
theorem Forbidden.card_outcomes {I A : Type*} [Fintype I] [Fintype A]
    (t : Forbidden I A) :
    t.outcomes.card * Fintype.card A ^ 2 = Fintype.card A ^ Fintype.card I := by
  classical
  let rest := (univ.erase t.first).erase t.second
  have h₁ : t.first ∉ rest := by simp [rest]
  have h₂ : t.second ∉ rest := by simp [rest]
  have h₁' : t.first ∉ insert t.second rest := by simp [t.distinct, h₁]
  have hall : insert t.first (insert t.second rest) = univ := by
    ext k
    by_cases hi : k = t.first <;> by_cases hj : k = t.second <;> simp [rest,hi,hj]
  have hcount : rest.card + 2 = Fintype.card I := by
    simpa [card_insert_of_notMem h₁', card_insert_of_notMem h₂, Nat.add_assoc]
      using congrArg Finset.card hall
  have hprod : (∏ k ∈ rest, (if k = t.first then {t.firstValue}
      else if k = t.second then {t.secondValue} else (univ : Finset A)).card)
      = Fintype.card A ^ rest.card := by
    rw [← Finset.prod_const]
    apply prod_congr rfl
    intro k hk
    have hk' : k ≠ t.second ∧ k ≠ t.first := by simpa [rest] using hk
    simp [hk'.1, hk'.2]
  rw [Forbidden.outcomes, Fintype.card_piFinset, ← hall, prod_insert h₁', prod_insert h₂]
  simp [Ne.symm t.distinct, hprod, ← pow_add, hcount]

/-- No fewer than |A|² two-coordinate records can forbid every assignment. -/
theorem avoid_forbidden {I A : Type*} [Fintype I] [Fintype A] [Nonempty A]
    (records : Finset (Forbidden I A)) (hsmall : records.card < Fintype.card A ^ 2) :
    ∃ assignment : I → A, ∀ t ∈ records,
      ¬(assignment t.first = t.firstValue ∧ assignment t.second = t.secondValue) := by
  classical
  obtain ⟨h,hh⟩ := good_outcome records Forbidden.outcomes 1 (Fintype.card A ^ 2)
    (fun t _ => by rw [t.card_outcomes, Nat.mul_one, Fintype.card_fun])
    (by simpa using hsmall) Fintype.card_pos
  exact ⟨h, fun t ht hbad => hh t ht ((t.mem_outcomes h).mpr hbad)⟩

#print axioms avoid_forbidden
end NakamotoOzekiProjective
