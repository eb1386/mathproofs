import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NormProjectionCover

variable {L : Type*} [Field L]

/-- The degree-two linearized polynomial. -/
def lin (s : L →+* L) (A B D y : L) : L := A * s (s y) + B * s y + D * y

/-- The projective polynomial, written for a field automorphism rather than a
numeric Frobenius exponent. -/
def proj (s : L →+* L) (A B D x : L) : L := A * s x * x + B * x + D

theorem labelSubstitution (s : L →+* L) (A B D y : L) (hy : y ≠ 0) :
    proj s A B D (s y / y) = 0 ↔ lin s A B D y = 0 := by
  have hsy : s y ≠ 0 := (map_ne_zero s).mpr hy
  have eq : proj s A B D (s y / y) * y = lin s A B D y := by
    unfold proj lin
    rw [map_div₀]
    field_simp
  rw [← eq, mul_eq_zero]
  simp [hy]

def moore (s : L →+* L) (x y : L) : L := x * s y + s x * y

variable [CharP L 2]

/-- A zero Moore determinant gives binary dependence when the fixed field consists
of zero and one. -/
theorem dependentPair (s : L →+* L) (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1)
    {x y : L} (hx : x ≠ 0) (hm : moore s x y = 0) : y = 0 ∨ y = x := by
  have hsx : s x ≠ 0 := (map_ne_zero s).mpr hx
  have cross : x * s y = s x * y := CharTwo.add_eq_zero.mp hm
  have ratio : s (y / x) = y / x := by
    rw [map_div₀, div_eq_div_iff hsx hx]
    simpa [mul_comm] using cross
  rcases fixed _ ratio with h | h
  · exact Or.inl ((div_eq_zero_iff.mp h).resolve_right hx)
  · exact Or.inr ((div_eq_one_iff_eq hx).mp h)

/-- The relabeling y ↦ s(y)/y is injective on nonzero field elements. -/
theorem distinctLabels (s : L →+* L) (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1)
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (eq : s y / y = s x / x) : y = x := by
  apply (dependentPair s fixed hx ?_).resolve_left hy
  apply CharTwo.add_eq_zero.mpr
  simpa [mul_comm] using (div_eq_div_iff hy hx).mp eq

/-- Every nonzero projective value has one label over a finite field. -/
theorem uniqueLabel [Finite L] (s : L →+* L)
    (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1) (v : L) (hv : v ≠ 0) :
    ∃! y : L, y ≠ 0 ∧ s y / y = v := by
  let label (u : {z : L // z ≠ 0}) : {z : L // z ≠ 0} :=
    ⟨s u.val / u.val, div_ne_zero ((map_ne_zero s).mpr u.property) u.property⟩
  have inj : Function.Injective label := by
    intro x y hh
    exact Subtype.ext (distinctLabels s fixed y.property x.property (congrArg Subtype.val hh))
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.mp inj ⟨v, hv⟩
  have hit : s u.val / u.val = v := congrArg Subtype.val hu
  exact ⟨u.val, ⟨u.property, hit⟩, fun y h =>
    distinctLabels s fixed u.property h.1 (h.2.trans hit.symm)⟩

def graphValue (s : L ≃+* L) (C b t : L) : L := b / t + s.symm (C*t*b)

/-- The equation of a single norm graph is equivalent to the projective
equation at the inverse graph parameter. -/
theorem graphEquation (s : L ≃+* L) (C a b t : L) (ht : t ≠ 0) :
    a = graphValue s C b t ↔ proj s.toRingHom (s b) (s a) (C*b) t⁻¹ = 0 := by
  have product : proj s.toRingHom (s b) (s a) (C*b) t⁻¹ * t = s a + s (graphValue s C b t) := by
    simp only [proj, graphValue, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_inv₀, map_add, map_div₀, RingEquiv.apply_symm_apply]
    field_simp
    ring
  have rearrange : (s a = s (graphValue s C b t)) ↔ s a + s (graphValue s C b t) = 0 :=
    CharTwo.add_eq_zero.symm
  rw [← s.injective.eq_iff, rearrange, ← product, mul_eq_zero]
  simp [ht]

/-- Two distinct graph parameters lead to a single equation in the label of b. -/
theorem graphIntersection (s : L ≃+* L) (C b t u : L) (hb : b ≠ 0) (htu : t ≠ u) :
    graphValue s C b t = graphValue s C b u ↔
      s b / b = C*(t+u) / s (t⁻¹ + u⁻¹) := by
  have hden : s (t⁻¹ + u⁻¹) ≠ 0 := (map_ne_zero s).mpr
    (fun h => htu (inv_inj.mp (CharTwo.add_eq_zero.mp h)))
  have expand : s (graphValue s C b t + graphValue s C b u) =
      s b * s (t⁻¹+u⁻¹) + C*(t+u)*b := by
    simp only [graphValue, div_eq_mul_inv, map_add, map_mul, map_inv₀, RingEquiv.apply_symm_apply]
    ring
  rw [div_eq_div_iff hb hden]
  calc
    _ ↔ graphValue s C b t + graphValue s C b u = 0 := CharTwo.add_eq_zero.symm
    _ ↔ s (graphValue s C b t + graphValue s C b u) = 0 := by rw [map_eq_zero]
    _ ↔ _ := by rw [expand, CharTwo.add_eq_zero]

theorem uniqueCommonMask [Finite L] (s : L ≃+* L)
    (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1)
    (C t u : L) (hC : C ≠ 0) (htu : t ≠ u) :
    ∃! b : L, b ≠ 0 ∧ graphValue s C b t = graphValue s C b u := by
  have num : C * (t+u) ≠ 0 := mul_ne_zero hC (fun h => htu (CharTwo.add_eq_zero.mp h))
  have den : s (t⁻¹+u⁻¹) ≠ 0 := (map_ne_zero s).mpr
    (fun h => htu (inv_inj.mp (CharTwo.add_eq_zero.mp h)))
  obtain ⟨b, hb, unique⟩ := uniqueLabel s.toRingHom fixed _ (div_ne_zero num den)
  exact ⟨b, ⟨hb.1, (graphIntersection s C b t u hb.1 htu).mpr hb.2⟩,
    fun y h => unique y ⟨h.1, (graphIntersection s C y t u h.1 htu).mp h.2⟩⟩

/-- The determinant of two roots itself satisfies a first-order equation. -/
theorem determinantEquation (s : L →+* L) {A B D x y : L}
    (hx : lin s A B D x = 0) (hy : lin s A B D y = 0) :
    A * s (moore s x y) = D * moore s x y := by
  have xeq : A * s (s x) = B * s x + D * x := CharTwo.add_eq_zero.mp (by
    simpa only [lin, add_assoc] using hx)
  have yeq : A * s (s y) = B * s y + D * y := CharTwo.add_eq_zero.mp (by
    simpa only [lin, add_assoc] using hy)
  calc
    A * s (moore s x y) = s x * (A * s (s y)) + s y * (A * s (s x)) := by
      simp only [moore, map_add, map_mul]
      ring
    _ = (B * s x * s y + B * s x * s y) + D * moore s x y := by
      rw [xeq, yeq]
      unfold moore
      ring
    _ = D * moore s x y := by rw [CharTwo.add_self_eq_zero, zero_add]

private theorem firstOrder (s : L →+* L) (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1)
    {A D x y : L} (hA : A ≠ 0) (hx : x ≠ 0) (ex : A * s x = D * x)
    (ey : A * s y = D * y) : y = 0 ∨ y = x := by
  apply dependentPair s fixed hx
  apply CharTwo.add_eq_zero.mpr
  apply mul_left_cancel₀ hA
  calc
    A * (x * s y) = x * (A * s y) := by ring
    _ = y * (D * x) := by rw [ey]; ring
    _ = A * (s x * y) := by rw [← ex]; ring

/-- The roots are exactly zero and the three labels of the binary projective
line spanned by any two distinct nonzero roots. -/
theorem exactXorTriple (s : L →+* L) (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1)
    {A B D x y : L} (hA : A ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : y ≠ x)
    (rx : lin s A B D x = 0) (ry : lin s A B D y = 0) (z : L) :
    lin s A B D z = 0 ↔ z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
  have nonzero : moore s x y ≠ 0 := fun h => hxy ((dependentPair s fixed hx h).resolve_left hy)
  constructor
  · intro rz
    rcases firstOrder s fixed hA nonzero (determinantEquation s rx ry)
        (determinantEquation s rx rz) with hz | hz
    · rcases dependentPair s fixed hx hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have sum : moore s x (z + y) = 0 := calc
        moore s x (z + y) = moore s x z + moore s x y := by
          simp only [moore, map_add]
          ring
        _ = 0 := by rw [hz, CharTwo.add_self_eq_zero]
      rcases dependentPair s fixed hx sum with h | h
      · exact Or.inr (Or.inr (Or.inl (CharTwo.add_eq_zero.mp h)))
      · exact Or.inr (Or.inr (Or.inr (CharTwo.add_eq_iff_eq_add.mp h)))
  · rintro (rfl | rfl | rfl | rfl)
    · simp [lin]
    · exact rx
    · exact ry
    · calc
        lin s A B D (x + y) = lin s A B D x + lin s A B D y := by
          simp only [lin, map_add]
          ring
        _ = 0 := by rw [rx, ry, add_zero]

theorem maskAtLabel (s : L ≃+* L) (C a b y : L) (hy : y ≠ 0) :
    a = graphValue s C b (s y / y)⁻¹ ↔ lin s.toRingHom (s b) (s a) (C*b) y = 0 := by
  have ht := inv_ne_zero (div_ne_zero ((map_ne_zero s).mpr hy) hy)
  rw [graphEquation s C a b _ ht, inv_inv]
  exact labelSubstitution s.toRingHom (s b) (s a) (C*b) y hy

/-- For the actual norm graph formula, the incidence set of a shared mask
consists exactly of the two given nonzero labels and their binary sum. -/
theorem incidentGraphTriple (s : L ≃+* L) (fixed : ∀ t : L, s t = t → t = 0 ∨ t = 1)
    (C a b x y z : L) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : y ≠ x) (hz : z ≠ 0)
    (gx : a = graphValue s C b (s x / x)⁻¹) (gy : a = graphValue s C b (s y / y)⁻¹) :
    a = graphValue s C b (s z / z)⁻¹ ↔ z = x ∨ z = y ∨ z = x + y := by
  rw [maskAtLabel s C a b z hz]
  have rx := (maskAtLabel s C a b x hx).mp gx
  have ry := (maskAtLabel s C a b y hy).mp gy
  simpa [hz] using exactXorTriple s.toRingHom fixed ((map_ne_zero s).mpr hb) hx hy hxy rx ry z

/-- n = q-1 nonisolated projections, t triple masks, u masks private among
those projections. The isolated projection adds n further private masks. -/
theorem coverCounts (n t u : ℤ) (pairs : 6*t = n*(n-1))
    (incidences : u + 3*t = n^2) :
    2*(u+n) = n*(n+3) ∧ 3*(u+n+t) = 2*((n+1)^2-1) := by
  constructor <;> nlinarith

theorem tenBitCounts (t u : ℤ) (pairs : 6*t = 31*30) (incidences : u+3*t = 31^2) :
    t = 155 ∧ u+31 = 527 ∧ u+31+t = 682 := by omega

#print axioms labelSubstitution
#print axioms dependentPair
#print axioms distinctLabels
#print axioms uniqueLabel
#print axioms graphEquation
#print axioms graphIntersection
#print axioms uniqueCommonMask
#print axioms determinantEquation
#print axioms exactXorTriple
#print axioms incidentGraphTriple
#print axioms coverCounts
#print axioms tenBitCounts

end NormProjectionCover
