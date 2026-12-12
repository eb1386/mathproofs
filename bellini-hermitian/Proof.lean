import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel

namespace Type64

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

private theorem eq_of_xor_zero (two : ∀ x : V, x + x = 0)
    {a b : V} (h : a + b = 0) : a = b := by
  calc
    a = (a + b) + b := by rw [add_assoc, two, add_zero]
    _ = b := by rw [h, zero_add]

private theorem polar_pair (two : ∀ x : V, x + x = 0) (B : V → V → T)
    (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    {x v w : V} (hx : x ≠ 0) (h : B x v = B x w) :
    v + w = 0 ∨ v + w = x := by
  apply (ker x hx _).mp
  calc
    B x (v + w) = B x w + B x w := by rw [add, h]
    _ = B x (w + w) := (add x w w).symm
    _ = B x 0 := by rw [two]
    _ = 0 := (ker x hx 0).mpr (Or.inl rfl)

/-- A pointwise output isometry has no nonzero fixed point unless it is the identity. -/
theorem fixedPoint (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (P : V ≃+ V) (hp : ∀ x y, B (P x) (P y) = B x y)
    (ne : P ≠ AddEquiv.refl V) {x : V} (hx : P x = x) : x = 0 := by
  by_contra hx0
  have displacement {v : V} (hv : v ≠ 0) (fixv : P v = v) (u : V) :
      P u + u = 0 ∨ P u + u = v :=
    polar_pair two B add ker hv (by simpa only [fixv] using hp v u)
  have twoFixed {v : V} (hv : v ≠ 0) (hvx : v ≠ x) (fixv : P v = v) : False := by
    apply ne
    ext u
    change P u = u
    rcases displacement hx0 hx u with h | h
    · exact eq_of_xor_zero two h
    · rcases displacement hv fixv u with h' | h'
      · exact eq_of_xor_zero two h'
      · exact (hvx (h'.symm.trans h)).elim
  obtain ⟨y, z, hy, hyx, hz, hzx, hzy, hzxy⟩ := size x
  rcases displacement hx0 hx y with h | h
  · exact twoFixed hy hyx (eq_of_xor_zero two h)
  rcases displacement hx0 hx z with h' | h'
  · exact twoFixed hz hzx (eq_of_xor_zero two h')
  have fixedSum : P (y + z) = y + z := by
    apply eq_of_xor_zero two
    calc
      P (y + z) + (y + z) = (P y + y) + (P z + z) := by rw [map_add]; abel
      _ = 0 := by rw [h, h', two]
  apply twoFixed (v := y + z) _ _ fixedSum
  · exact fun hz0 => hzy (eq_of_xor_zero two hz0).symm
  · intro heq
    apply hzxy
    calc
      z = (y + z) + y := by rw [add_comm y z, add_assoc, two, add_zero]
      _ = x + y := by rw [heq]

/-- Every nonidentity pointwise output isometry has inverse x ↦ P x + x. -/
theorem inverseShift (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (P : V ≃+ V) (hp : ∀ x y, B (P x) (P y) = B x y)
    (ne : P ≠ AddEquiv.refl V) : ∀ x, P.symm x = P x + x := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hpolar : B x (P.symm x) = B x (P x) := by
    calc
      B x (P.symm x) = B (P x) (P (P.symm x)) := (hp x (P.symm x)).symm
      _ = B x (P x) := by rw [P.apply_symm_apply, sym]
  rcases polar_pair two B add ker hx hpolar with h | h
  · have hsame := eq_of_xor_zero two h
    have hsq : P (P x) = x := by rw [← hsame, P.apply_symm_apply]
    have hfix : P (P x + x) = P x + x := by rw [map_add, hsq, add_comm]
    have hzero := fixedPoint two size B add ker P hp ne hfix
    have hfixx := eq_of_xor_zero two hzero
    exact (hx (fixedPoint two size B add ker P hp ne hfixx)).elim
  · calc
      P.symm x = (P.symm x + P x) + P x := by rw [add_assoc, two, add_zero]
      _ = P x + x := by rw [h, add_comm]

#print axioms fixedPoint
#print axioms inverseShift

end Type64


namespace Type64

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

/-- Two nontrivial isometries are inverse or equal. -/
theorem kernelGenerator (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (P S : V ≃+ V) (hp : ∀ x y, B (P x) (P y) = B x y)
    (hs : ∀ x y, B (S x) (S y) = B x y)
    (np : P ≠ AddEquiv.refl V) (ns : S ≠ AddEquiv.refl V) :
    S = P ∨ S = P.symm := by
  have inv := inverseShift two size B add sym ker
  have comm (R : V ≃+ V) (hr : ∀ x y, B (R x) (R y) = B x y)
      (nr : R ≠ AddEquiv.refl V) (h : R ≠ P.symm) (x : V) :
      P (R x) + P x + R x = R (P x) := by
    have non : P.trans R ≠ AddEquiv.refl V := by
      intro e
      apply h
      ext y
      have a : R (P (P.symm y)) = P.symm y := DFunLike.congr_fun e (P.symm y)
      rwa [P.apply_symm_apply] at a
    have keep : ∀ u v, B (R (P u)) (R (P v)) = B u v :=
      fun u v => (hr (P u) (P v)).trans (hp u v)
    have a : P.symm (R.symm x) = R (P x) + x := inv (P.trans R) keep non x
    rw [inv P hp np, inv R hr nr, map_add, ← add_assoc] at a
    exact add_right_cancel a
  by_cases h : S = P
  · exact Or.inl h
  by_cases h' : S = P.symm
  · exact Or.inr h'
  exfalso
  have keep : ∀ x y, B (S.symm x) (S.symm y) = B x y := by
    intro x y
    simpa only [S.apply_symm_apply] using (hs (S.symm x) (S.symm y)).symm
  have ns' : S.symm ≠ AddEquiv.refl V := fun e =>
    ns (by simpa using congrArg AddEquiv.symm e)
  have different : S.symm ≠ P.symm := fun e =>
    h (by simpa using congrArg AddEquiv.symm e)
  obtain ⟨x, _, hx, _⟩ := size 0
  have eq := comm S.symm keep ns' different x
  rw [inv S hs ns, inv S hs ns, map_add, ← comm S hs ns h' x] at eq
  apply hx
  apply add_left_cancel (a := P (S x) + P x + P x + S x)
  calc
    _ = P (S x + 0) + P x + P x + (S x + x) := by rw [add_zero]; abel
    _ = P (S x) + P x + S x + P x := by rw [add_zero]; exact eq
    _ = _ := by abel

/-- The linear input map intertwines the two scalar actions, up to inversion.
    The binary output change is completely arbitrary. -/
theorem polarConjugacy (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B D : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (P R A : V ≃+ V) (C : T ≃+ T)
    (hp : ∀ x y, B (P x) (P y) = B x y) (np : P ≠ AddEquiv.refl V)
    (hr : ∀ x y, D (R x) (R y) = D x y) (nr : R ≠ AddEquiv.refl V)
    (he : ∀ x y, D (A x) (A y) = C (B x y)) :
    (∀ x, R (A x) = A (P x)) ∨ (∀ x, R (A x) = A (P.symm x)) := by
  let S := (A.trans R).trans A.symm
  have conj (x : V) : A (S x) = R (A x) := A.apply_symm_apply _
  have hs (x y : V) : B (S x) (S y) = B x y := by
    apply C.injective
    rw [← he, ← he, conj, conj, hr]
  have ns : S ≠ AddEquiv.refl V := by
    intro eq
    apply nr
    ext x
    have a := conj (A.symm x)
    rw [eq, AddEquiv.refl_apply, A.apply_symm_apply] at a
    exact a.symm
  rcases kernelGenerator two size B add sym ker P S hp hs np ns with e|e
  · left
    intro x
    rw [← conj, e]
  · right
    intro x
    rw [← conj, e]

/-- The polar of a function whose value at zero is zero. -/
def pol (F : V → T) (x y : V) := F (x + y) + (F x + F y)

/-- Translating the input of a quadratic map only adds an affine term.
    This version keeps the output linear part in the equation. -/
theorem polarOfEA (twoT : ∀ t : T, t + t = 0)
    (F G : V → T) (f0 : F 0 = 0)
    (dadd : ∀ x y z, pol G x (y + z) = pol G x y + pol G x z)
    (A : V ≃+ V) (C : T ≃+ T) (L : V →+ T) (b : V) (c : T)
    (ea : ∀ x, G (A x + b) = C (F x) + L x + c) :
    ∀ x y, pol G (A x) (A y) = C (pol F x y) := by
  have hb : G b = c := by simpa [f0] using ea 0
  have split (x : V) : G (A x) = C (F x) + (L x + pol G b (A x)) := by
    unfold pol
    rw [add_comm b (A x), ea, hb]
    symm
    calc
      _ = G (A x) + (C (F x) + C (F x)) + (L x + L x) + (c + c) := by abel
      _ = G (A x) := by rw [twoT, twoT, twoT, add_zero, add_zero, add_zero]
  intro x y
  unfold pol
  rw [← map_add A, split, split, split, map_add L, map_add A, dadd,
      map_add C, map_add C]
  calc
    _ = C (F (x+y)) + (C (F x) + C (F y)) + (L x + L x) + (L y + L y)
          + (pol G b (A x) + pol G b (A x)) + (pol G b (A y) + pol G b (A y)) := by abel
    _ = _ := by rw [twoT, twoT, twoT, twoT, add_zero, add_zero, add_zero, add_zero]

/-- For canonical triplicate maps, the original linear parts already give
    strict linear equivalence, and the input part intertwines the two generators. -/
theorem canonicalEA (two : ∀ x : V, x + x = 0) (twoT : ∀ t : T, t + t = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (F G : V → T) (f0 : F 0 = 0)
    (add : ∀ x y z, pol F x (y + z) = pol F x y + pol F x z)
    (dadd : ∀ x y z, pol G x (y + z) = pol G x y + pol G x z)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, pol F x y = 0 ↔ y = 0 ∨ y = x)
    (P R A : V ≃+ V) (C : T ≃+ T)
    (fp : ∀ x, F (P x) = F x) (np : P ≠ AddEquiv.refl V)
    (gr : ∀ x, G (R x) = G x) (nr : R ≠ AddEquiv.refl V)
    (L : V →+ T) (b : V) (c : T)
    (ea : ∀ x, G (A x + b) = C (F x) + L x + c) :
    ((∀ x, R (A x) = A (P x)) ∨ (∀ x, R (A x) = A (P.symm x))) ∧
    (∀ x, G (A x) = C (F x)) := by
  have he := polarOfEA twoT F G f0 dadd A C L b c ea
  have sym (x y : V) : pol F x y = pol F y x := by
    unfold pol
    rw [add_comm x y, add_comm (F x) (F y)]
  have hp (x y : V) : pol F (P x) (P y) = pol F x y := by
    unfold pol
    rw [← map_add, fp, fp, fp]
  have hr (x y : V) : pol G (R x) (R y) = pol G x y := by
    unfold pol
    rw [← map_add, gr, gr, gr]
  have h := polarConjugacy two size (pol F) (pol G) add sym ker P R A C hp np hr nr he
  have same (x : V) : G (A (P x)) = G (A x) := by
    rcases h with e|e
    · rw [← e, gr]
    · have u := e (P x)
      rw [P.symm_apply_apply] at u
      rw [← u, gr]
  have shift := inverseShift two size (pol F) add sym ker P hp np
  refine ⟨h, fun x => ?_⟩
  have gprev : G (A (P.symm x)) = G (A x) := by
    simpa only [P.apply_symm_apply] using (same (P.symm x)).symm
  have fprev : F (P.symm x) = F x := by
    simpa only [P.apply_symm_apply] using (fp (P.symm x)).symm
  have w := he (P x) x
  unfold pol at w
  rw [← map_add A, ← shift, gprev, same, twoT, add_zero, fprev, fp, twoT, add_zero] at w
  exact w

#print axioms kernelGenerator
#print axioms polarConjugacy
#print axioms polarOfEA
#print axioms canonicalEA

/-- Construct the normalized invariant representative directly from the
    generator returned by the recognition equations. -/
theorem canonicalRepresentative
    (twoT : ∀ t : T, t + t = 0)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (P : V ≃+ V) (hp : ∀ x y, B (P x) (P y) = B x y)
    (hs : ∀ x y, B (P x) y + B x (P y) = B x y) :
    let F := fun x => B x (P x)
    F 0 = 0 ∧ (∀ x, F (P x) = F x) ∧ (∀ x y, pol F x y = B x y) := by
  have left (x y z : V) : B (x+y) z = B x z + B y z := by
    rw [sym, add, sym z x, sym z y]
  refine ⟨?_, fun x => hp x (P x), ?_⟩
  · have a := add 0 0 0
    rw [zero_add, twoT] at a
    simpa using a
  · intro x y
    change B (x+y) (P (x+y)) + (B x (P x) + B y (P y)) = B x y
    rw [map_add, left, add, add, sym y (P x)]
    calc
      _ = B (P x) y + B x (P y) + (B x (P x) + B x (P x)) +
        (B y (P y) + B y (P y)) := by abel
      _ = B x y := by rw [hs, twoT, twoT, add_zero, add_zero]

#print axioms canonicalRepresentative

end Type64

namespace Type64

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

private theorem equalOfSum (two : ∀ x : V, x + x = 0)
    {x y : V} (h : x + y = 0) : x = y := by
  calc
    x = (x + y) + y := by rw [add_assoc, two, add_zero]
    _ = y := by rw [h, zero_add]

private theorem polarZero (B : V → V → T)
    (add : ∀ x y z, B x (y + z) = B x y + B x z) (x : V) : B x 0 = 0 := by
  have h := add x 0 0
  rw [zero_add] at h
  calc
    B x 0 = (B x 0 + B x 0) - B x 0 := by abel
    _ = 0 := by rw [← h, sub_self]

private theorem pointwiseScalar (D : V →+ V) (h : ∀ x, D x = 0 ∨ D x = x) :
    (∀ x, D x = 0) ∨ ∀ x, D x = x := by
  by_cases hu : ∃ u, u ≠ 0 ∧ D u = 0
  · obtain ⟨u, hu, hDu⟩ := hu
    left
    intro v
    rcases h v with hv | hv
    · exact hv
    rcases h (u + v) with huv | huv
    · simpa only [map_add, hDu, zero_add] using huv
    · rw [map_add, hDu, zero_add, hv] at huv
      have hzero : (0 : V) + v = u + v := by simpa only [zero_add] using huv
      exact (hu (add_right_cancel hzero).symm).elim
  · right
    intro v
    rcases h v with hv | hv
    · by_cases hz : v = 0
      · exact hv.trans hz.symm
      · exact (hu ⟨v, hz, hv⟩).elim
    · exact hv

private theorem squareZero (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (D : V →+ V) (adj : ∀ x y, B (D x) y = B x (D y))
    (nil : ∀ x, D (D x) = 0) : D = 0 := by
  ext u
  change D u = 0
  by_contra hu
  have line {v : V} (hv : D v = 0) : v = 0 ∨ v = D u :=
    (ker _ hu _).mp (by rw [adj, hv, polarZero B add])
  obtain ⟨y, z, hy, hyu, hz, hzu, hzy, hzuy⟩ := size (D u)
  have outside {v : V} (hv : v ≠ 0) (hvu : v ≠ D u) : D v = D u := by
    rcases line (nil v) with h | h
    · exact (Or.elim (line h) hv hvu).elim
    · exact h
  have hsum : D (y + z) = 0 := by rw [map_add, outside hy hyu, outside hz hzu, two]
  rcases line hsum with h | h
  · exact hzy (equalOfSum two h).symm
  · apply hzuy
    calc
      z = (y + z) + y := by rw [add_comm y z, add_assoc, two, add_zero]
      _ = D u + y := by rw [h]

private theorem selfAdjointScalar (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (D : V →+ V) (adj : ∀ x y, B (D x) y = B x (D y)) :
    D = 0 ∨ D = AddMonoidHom.id V := by
  have alt (x : V) : B x x = 0 := by
    by_cases hx : x = 0
    · subst x
      exact polarZero B add _
    · exact (ker x hx x).mpr (Or.inr rfl)
  have hp (x : V) : (D.comp D) x = 0 ∨ (D.comp D) x = x := by
    by_cases hx : x = 0
    · simp [hx]
    · apply (ker x hx (D (D x))).mp
      rw [← adj, alt]
  rcases pointwiseScalar (D.comp D) hp with h | h
  · exact Or.inl (squareZero two size B add ker D adj h)
  · let J := D + AddMonoidHom.id V
    have adjJ (x y : V) : B (J x) y = B x (J y) := by
      change B (D x + x) y = B x (D y + y)
      calc
        B (D x + x) y = B y (D x) + B y x := by rw [sym (D x + x) y, add]
        _ = B x (D y + y) := by rw [sym y (D x), adj, sym y x, add]
    have nilJ (x : V) : J (J x) = 0 := by
      change D (D x + x) + (D x + x) = 0
      have hs : D (D x) = x := h x
      rw [map_add, hs]
      calc
        x + D x + (D x + x) = (x + x) + (D x + D x) := by abel
        _ = 0 := by rw [two, two, add_zero]
    have hj := squareZero two size B add ker J adjJ nilJ
    right
    ext x
    apply equalOfSum two
    exact DFunLike.congr_fun hj x

/-- The kernel of the recognition system consists exactly of zero and the identity. -/
theorem homogeneousRecognition (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (D : V →+ V) :
    (∀ x y, B (D x) y + B x (D y) = 0) ↔ D = 0 ∨ D = AddMonoidHom.id V := by
  have twice (x y : V) : B x y + B x y = 0 := by
    rw [← add, two, polarZero B add]
  constructor
  · intro h
    apply selfAdjointScalar two size B add sym ker D
    intro x y
    apply add_right_cancel (b := B x (D y))
    rw [h, twice]
  · rintro (rfl | rfl) x y
    · change B 0 y + B x 0 = 0
      rw [sym 0 y, polarZero B add, polarZero B add, zero_add]
    · exact twice x y

#print axioms homogeneousRecognition

private theorem isotropicLine (B : V → V → T)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (p : V → Prop) (iso : ∀ x y, p x → p y → B x y = 0) :
    ∃ v, ∀ y, p y → y = 0 ∨ y = v := by
  by_cases h : ∃ x, p x ∧ x ≠ 0
  · obtain ⟨x, hpx, hx⟩ := h
    exact ⟨x, fun y hy => (ker x hx y).mp (iso x y hpx hy)⟩
  · refine ⟨0, fun y hy => Or.inl ?_⟩
    by_contra hne
    exact h ⟨y, hy, hne⟩

private theorem notTwoLines (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (u v : V) (h : ∀ w : V, w = 0 ∨ w = u ∨ w = v ∨ w = u + v) : False := by
  obtain ⟨y, z, hy, hyu, hz, hzu, hzy, hzuy⟩ := size u
  have last {w : V} (hw : w ≠ 0) (hwu : w ≠ u) : w = v ∨ w = u + v :=
    ((h w).resolve_left hw).resolve_left hwu
  rcases last hy hyu with h1 | h1 <;> rcases last hz hzu with h2 | h2
  · exact hzy (h2.trans h1.symm)
  · exact hzuy (by rw [h1, h2])
  · exact hzuy (by rw [h1, h2, ← add_assoc, two, zero_add])
  · exact hzy (h2.trans h1.symm)

/-- An inhomogeneous solution is itself a nonidentity isometry, with inverse S + I. -/
theorem inhomogeneousRecognition (two : ∀ x : V, x + x = 0)
    (size : ∀ x : V, ∃ y z : V, y ≠ 0 ∧ y ≠ x ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y)
    (B : V → V → T) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (ker : ∀ x : V, x ≠ 0 → ∀ y, B x y = 0 ↔ y = 0 ∨ y = x)
    (S : V →+ V) (h : ∀ x y, B (S x) y + B x (S y) = B x y) :
    ∃ P : V ≃+ V, (∀ x, P x = S x) ∧ P ≠ AddEquiv.refl V ∧
      (∀ x y, B (P x) (P y) = B x y) ∧ ∀ x, P.symm x = S x + x := by
  have twice (x y : V) : B x y + B x y = 0 := by
    rw [← add, two, polarZero B add]
  have shifted (x y : V) : B (S x) y = B x (S y + y) := by
    calc
      B (S x) y = B x (S y) + (B (S x) y + B x (S y)) := by
        rw [add_left_comm, twice, add_zero]
      _ = B x (S y + y) := by rw [h, add]
  let E := S.comp S + S
  have point (x : V) : E x = 0 ∨ E x = x := by
    by_cases hx : x = 0
    · simp [hx]
    · apply (ker x hx (S (S x) + S x)).mp
      rw [← shifted x (S x)]
      by_cases hs : S x = 0
      · rw [hs, polarZero B add]
      · exact (ker (S x) hs (S x)).mpr (Or.inr rfl)
  have regular (x : V) : S (S x) + S x = x := by
    rcases pointwiseScalar E point with nil | id
    · have idem (v : V) : S (S v) = S v := equalOfSum two (nil v)
      have fixedIso (v w : V) (hv : S v = v) (hw : S w = w) : B v w = 0 := by
        have hh := h v w
        rw [hv, hw, twice] at hh
        exact hh.symm
      have zeroIso (v w : V) (hv : S v = 0) (hw : S w = 0) : B v w = 0 := by
        have hh := h v w
        rw [hv, hw, sym 0 w, polarZero B add, polarZero B add, zero_add] at hh
        exact hh.symm
      obtain ⟨u, hu⟩ := isotropicLine B ker (fun v => S v = v) fixedIso
      obtain ⟨v, hv⟩ := isotropicLine B ker (fun w => S w = 0) zeroIso
      exfalso
      apply notTwoLines two size u v
      intro w
      have ht : S (S w + w) = 0 := by rw [map_add, idem, two]
      have hw : w = S w + (S w + w) := by rw [← add_assoc, two, zero_add]
      rcases hu (S w) (idem w) with h1 | h1 <;> rcases hv (S w + w) ht with h2 | h2
      · rw [h2, h1, add_zero] at hw
        exact Or.inl hw
      · rw [h2, h1, zero_add] at hw
        exact Or.inr (Or.inr (Or.inl hw))
      · rw [h2, h1, add_zero] at hw
        exact Or.inr (Or.inl hw)
      · rw [h2, h1] at hw
        exact Or.inr (Or.inr (Or.inr hw))
    · exact id x
  let P : V ≃+ V :=
    { S with
      invFun := fun x => S x + x
      left_inv := regular
      right_inv := fun x => by
        change S (S x + x) = x
        rw [map_add, regular] }
  refine ⟨P, fun _ => rfl, ?_, ?_, fun _ => rfl⟩
  · intro hid
    obtain ⟨x, _, hx, _⟩ := size 0
    have hfix (w : V) : S w = w := DFunLike.congr_fun hid w
    have hzero := regular x
    rw [hfix, hfix, two] at hzero
    exact hx hzero.symm
  · intro x y
    change B (S x) (S y) = B x y
    rw [shifted, regular]

#print axioms inhomogeneousRecognition

end Type64
