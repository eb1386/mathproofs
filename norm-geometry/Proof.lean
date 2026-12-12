import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SecondNormCover

variable {L : Type*} [Field L] [CharP L 2]

private theorem square_inj {x y : L} (h : x^2 = y^2) : x = y := frobenius_inj L 2 h

private theorem square_add (x y : L) : (x+y)^2 = x^2 + y^2 := map_add (frobenius L 2) x y

noncomputable def root [PerfectRing L 2] (x : L) : L := (frobeniusEquiv L 2).symm x

theorem root_sq [PerfectRing L 2] (x : L) : (root x)^2 = x :=
  (frobeniusEquiv L 2).apply_symm_apply x

/-- Recover the original shared root, the second root and the third edge label.
The reciprocals of the edge labels lie on a binary projective line. -/
theorem edgeGeometry [PerfectRing L 2] (y z : L) (hy : y ≠ 0) (hz : z ≠ 0) (hne : y ≠ z) :
    let c := root (y*z)
    let d := root (y*(y+z))
    let e := root (z*(y+z))
    c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ c ≠ d ∧ c+d = y ∧ c^2/(c+d) = z ∧
      e = c*d/(c+d) ∧ c⁻¹+d⁻¹ = e⁻¹ := by
  let c := root (y*z)
  let d := root (y*(y+z))
  let e := root (z*(y+z))
  have zz : y+z ≠ 0 := fun h => hne (CharTwo.add_eq_zero.mp h)
  have hc : c^2 = y*z := root_sq _
  have hd : d^2 = y*(y+z) := root_sq _
  have he : e^2 = z*(y+z) := root_sq _
  have cn : c ≠ 0 := fun h => mul_ne_zero hy hz (by rw [← hc, h]; simp)
  have dn : d ≠ 0 := fun h => mul_ne_zero hy zz (by rw [← hd, h]; simp)
  have en : e ≠ 0 := fun h => mul_ne_zero hz zz (by rw [← he, h]; simp)
  have sum : c+d = y := by
    apply square_inj
    rw [square_add, hc, hd, mul_add, add_left_comm, CharTwo.add_self_eq_zero, add_zero, pow_two]
  have dne : c ≠ d := fun h => hy (by rw [← sum, h, CharTwo.add_self_eq_zero])
  have third : e = c*d/y := by
    apply square_inj
    rw [div_pow, mul_pow, hc, hd, he]
    field_simp
  refine ⟨cn, dn, en, dne, sum, ?_, ?_, ?_⟩
  · change c^2/(c+d) = z
    rw [sum, hc]
    field_simp
  · change e = c*d/(c+d)
    rwa [sum]
  · change c⁻¹+d⁻¹ = e⁻¹
    rw [third, inv_div]
    field_simp
    linear_combination sum

/-- Every pair of distinct nonzero edge labels is realized. -/
theorem everyEdgePair [PerfectRing L 2] (c d : L) (hc : c ≠ 0) (hd : d ≠ 0) (hne : c ≠ d) :
    ∃ y z : L, y ≠ 0 ∧ z ≠ 0 ∧ y ≠ z ∧ c = root (y*z) ∧ d = root (y*(y+z)) := by
  let y := c+d
  let z := c^2/y
  have hy : y ≠ 0 := fun h => hne (CharTwo.add_eq_zero.mp h)
  have hz : z ≠ 0 := div_ne_zero (pow_ne_zero 2 hc) hy
  have first : y*z = c^2 := by dsimp [z]; field_simp
  have second : y*(y+z) = d^2 := by
    rw [mul_add, first, ← pow_two, show y = c+d from rfl, square_add, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add]
  refine ⟨y, z, hy, hz, ?_, square_inj (by rw [root_sq, first]), square_inj (by rw [root_sq, second])⟩
  intro eq
  rw [eq, CharTwo.add_self_eq_zero, mul_zero] at second
  exact pow_ne_zero 2 hd second.symm

def H (s : L ≃+* L) (a b y : L) : L := a*y + b*s y + s.symm (b*y)

def weight (s : L ≃+* L) (b y : L) : L := b*y*s y

omit [CharP L 2] in
private theorem inverseTerm (s : L ≃+* L) (b y : L) :
    s.symm (weight s b y) = s.symm (b*y)*y := by simp [weight]

/-- The root equation determines the scaled diagonal coefficient. -/
theorem rootDiagonal (s : L ≃+* L) (a b y : L) (hy : H s a b y = 0) :
    a*y^2 = weight s b y + s.symm (weight s b y) := by
  apply CharTwo.add_eq_zero.mp
  calc
    a*y^2 + (weight s b y + s.symm (weight s b y)) = y * H s a b y := by
      rw [inverseTerm]
      unfold weight H
      ring
    _ = 0 := by rw [hy, mul_zero]

/-- Normalizing at a radical root makes the operator an additive difference. -/
theorem operatorAtMultiple (s : L ≃+* L) (a b y u : L) (hy : H s a b y = 0) :
    let D := weight s b y
    let W := D*(u+s u)
    y*H s a b (y*u) = W+s.symm W := by
  let D := weight s b y
  have diag : a*y^2 = D + s.symm D := rootDiagonal s a b y hy
  calc
    y*H s a b (y*u) = (a*y^2)*u + D*s u + s.symm D*s.symm u := by
      dsimp only [D]
      rw [inverseTerm]
      simp only [H, weight, map_mul]
      ring
    _ = D*(u+s u) + s.symm (D*(u+s u)) := by
      rw [diag]
      simp only [map_mul, map_add, RingEquiv.symm_apply_apply]
      ring

/-- The characteristic equation is exactly the fixed-defect test. -/
theorem characteristicDefect [PerfectRing L 2] (s : L ≃+* L) (a b y u : L)
    (hy : H s a b y = 0) (yn : y ≠ 0) :
    let D := weight s b y
    let e := D*(u+s u)+root D
    H s a b (y*u) = root a ↔ s.symm e = e := by
  let D := weight s b y
  let W := D*(u+s u)
  let r := root D
  have diag : a*y^2 = D+s.symm D := rootDiagonal s a b y hy
  have square : y*root a = r + s.symm r := by
    apply square_inj
    rw [mul_pow, root_sq, mul_comm, diag, square_add, ← map_pow, show r^2 = D from root_sq _]
  have op : y*H s a b (y*u) = W+s.symm W := operatorAtMultiple s a b y u hy
  change H s a b (y*u) = root a ↔ s.symm (W+r) = W+r
  rw [← mul_right_inj' yn, op, square, map_add]
  calc
    _ ↔ (W+s.symm W)+(r+s.symm r)=0 := CharTwo.add_eq_zero.symm
    _ ↔ (s.symm W+s.symm r)+(W+r)=0 := by rw [show (W+s.symm W)+(r+s.symm r) =
        (s.symm W+s.symm r)+(W+r) by ac_rfl]
    _ ↔ _ := CharTwo.add_eq_zero

/-- A zero defect expresses the quadratic value as an Artin–Schreier
element. Every square-invariant additive trace kills it. -/
theorem zeroDefectTrace [PerfectRing L 2] (s : L ≃+* L) (T : L →+ L)
    (invariant : ∀ v : L, T (v^2) = T v) (D u : L) (hD : D ≠ 0)
    (defect : D*(u+s u)+root D = 0) : T (D*u*s u) = 0 := by
  let r := root D
  have sq : r^2 = D := root_sq _
  have rn : r ≠ 0 := fun h => hD (by rw [← sq, h]; simp)
  have e : D*(u+s u) = r := CharTwo.add_eq_zero.mp defect
  have ru : r*(u+s u) = 1 := by
    apply mul_left_cancel₀ rn
    rw [← mul_assoc, ← pow_two, sq, e, mul_one]
  rw [mul_add] at ru
  have rs : r*s u = 1+r*u := CharTwo.add_eq_iff_eq_add.mp (by rwa [add_comm] at ru)
  have value : D*u*s u = (r*u)^2+r*u := calc
    D*u*s u = (r*u)*(r*s u) := by rw [← sq]; ring
    _ = (r*u)^2+r*u := by rw [rs]; ring
  rw [value, map_add, invariant, CharTwo.add_self_eq_zero]

/-- Translation by the chosen root changes the quadratic trace by the
trace of its defect. At a binary defect this is the defect itself whenever
the trace takes 1 to 1. -/
theorem quadraticFlip [PerfectRing L 2] (s : L ≃+* L) (T : L →+ L)
    (invariant : ∀ v : L, T (v^2) = T v) (b y u : L) :
    let D := weight s b y
    T (weight s b (y*u+y)) + T (weight s b (y*u)) = T (D*(u+s u)+root D) := by
  let D := weight s b y
  have polar : weight s b (y*u+y) + weight s b (y*u) = D + D*(u+s u) := calc
    _ = (D*u*s u + D*u*s u) + (D + D*(u+s u)) := by
      simp only [weight, D, map_add, map_mul]
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
  have tr : T D = T (root D) := by
    calc
      T D = T ((root D)^2) := by rw [root_sq]
      _ = _ := invariant _
  change T (weight s b (y*u+y)) + T (weight s b (y*u)) = T (D*(u+s u)+root D)
  rw [← map_add, polar, map_add, map_add, tr, add_comm]

/-- Each pair of different nonzero radical roots supplies its actual J-edge:
the geometric-mean label satisfies the characteristic equation and its
quadratic value has trace zero. -/
theorem pairGivesEdge [PerfectRing L 2] (s : L ≃+* L)
    (fixed : ∀ v : L, s.symm v = v → v=0 ∨ v=1)
    (T : L →+ L) (invariant : ∀ v : L, T (v^2) = T v)
    (a b y z : L) (bn : b ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0) (ne : z ≠ y)
    (hy : H s a b y = 0) (hz : H s a b z = 0) :
    H s a b (root (y*z)) = root a ∧ T (weight s b (root (y*z))) = 0 := by
  let D := weight s b y
  let v := z/y
  let u := root v
  let r := root D
  have Dn : D ≠ 0 := mul_ne_zero (mul_ne_zero bn yn) ((map_ne_zero s).mpr yn)
  have vz : y*v = z := by dsimp [v]; field_simp
  have vn : v ≠ 0 := div_ne_zero zn yn
  have v1 : v ≠ 1 := fun h => ne ((div_eq_one_iff_eq yn).mp h)
  have vnfix : s v ≠ v := by
    intro h
    have hh : s.symm v = v := by rw [← h, s.symm_apply_apply, h]
    exact v1 ((fixed v hh).resolve_left vn)
  have rootTwo := operatorAtMultiple s a b y v hy
  rw [vz, hz, mul_zero] at rootTwo
  have w := fixed (D*(v+s v)) (CharTwo.add_eq_zero.mp rootTwo.symm).symm
  have one : D*(v+s v) = 1 := w.resolve_left (mul_ne_zero Dn (fun h => vnfix (CharTwo.add_eq_zero.mp h).symm))
  have sqr : r^2 = D := root_sq _
  have squ : u^2 = v := root_sq _
  have scale : r*(u+s u) = 1 := by
    apply square_inj
    rw [mul_pow, sqr, square_add, ← map_pow, squ, one, one_pow]
  have zero : D*(u+s u)+root D = 0 := by
    apply CharTwo.add_eq_zero.mpr
    change D*(u+s u) = r
    rw [← sqr, pow_two, mul_assoc, scale, mul_one]
  have label : y*u = root (y*z) := by
    apply square_inj
    rw [mul_pow, squ, root_sq, ← vz, pow_two, mul_assoc]
  rw [← label]
  constructor
  · apply (characteristicDefect s a b y u hy yn).mpr
    change s.symm (D*(u+s u)+root D) = D*(u+s u)+root D
    rw [zero, map_zero]
  · have value : weight s b (y*u) = D*u*s u := by
      dsimp [D, weight]
      rw [map_mul]
      ring
    rw [value]
    exact zeroDefectTrace s T invariant D u Dn zero

#print axioms edgeGeometry
#print axioms everyEdgePair
#print axioms rootDiagonal
#print axioms operatorAtMultiple
#print axioms characteristicDefect
#print axioms zeroDefectTrace
#print axioms quadraticFlip
#print axioms pairGivesEdge

end SecondNormCover
