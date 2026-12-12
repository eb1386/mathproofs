import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace TZHermitianFactors

/-- The exact slack for the smaller-rank branch. -/
theorem singularSmallIdentity (n k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) (hdim : 2*r ≤ n) :
    r*r + (n-r)*(k+1-r) + (r-1)*(n+k-1-2*r) = (n-1)*k+1 := by
  have hrn : r ≤ n := by omega
  have hkn : r ≤ k+1 := by omega
  have hone : 1 ≤ n := by omega
  have hsum : 1 ≤ n+k := by omega
  have hslack : 2*r ≤ n+k-1 := by omega
  zify [hrn, hkn, hr, hone, hsum, hslack]
  ring

/-- The combined image and common-kernel exponent for any singular factor. -/
theorem singularBound (n k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hdim : 2*r ≤ n) :
    min (r*r) (r*(k+1)) + (n-r)*(k+1-r) ≤ (n-1)*k+1 := by
  by_cases h : r ≤ k
  · have heq := singularSmallIdentity n k r hr h hdim
    have hmin := min_le_left (r*r) (r*(k+1))
    omega
  · have hz : k+1-r = 0 := by omega
    rw [hz, mul_zero, add_zero]
    apply (min_le_right _ _).trans
    have hn : 1 ≤ n := by omega
    zify [hn] at *
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ r-1) (by omega : (0 : ℤ) ≤ k-1),
      mul_nonneg (by omega : (0 : ℤ) ≤ n-2*r) (by omega : (0 : ℤ) ≤ k)]

private theorem coefficientBound (n k m : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 3 ≤ m) :
    n*(k/m+1) ≤ (n-1)*k+1 := by
  have hn : 1 ≤ n := by omega
  by_cases hone : k = 1
  · subst k
    rw [Nat.div_eq_of_lt (show 1 < m by omega)]
    omega
  · have hdiv : k/m ≤ k/3 := Nat.div_le_div_left hm (by decide)
    have hcoeff : k/m+1 ≤ k-1 := by omega
    apply (Nat.mul_le_mul_left n hcoeff).trans
    zify [hk, hn] at *
    nlinarith

/-- The odd-degree descent bound, valid for every degree at least three. -/
theorem oddFieldBound (n d k m s : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) (hdist : d+k=n)
    (hdim : m*s=n) : n*(s+1-(d ⌈/⌉ m)) ≤ (n-1)*k+1 := by
  let delta := d ⌈/⌉ m
  have hd : d ≤ m*delta := (ceilDiv_le_iff_le_mul (by omega : 0 < m)).mp le_rfl
  have hcoeff : s+1-delta ≤ k/m+1 := by
    by_cases h : delta ≤ s
    · have hsum : delta+(s-delta) = s := by omega
      have hs : m*delta + m*(s-delta) = n := by rw [← Nat.mul_add, hsum, hdim]
      have hprod : (s-delta)*m ≤ k := by rw [Nat.mul_comm]; omega
      have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hprod
      omega
    · rw [show s+1-delta=0 by omega]
      exact Nat.zero_le _
  exact (Nat.mul_le_mul_left n hcoeff).trans (coefficientBound n k m hk (by omega) hm)

/-- Increasing the smaller side of a rectangle with fixed side sum raises this bound. -/
theorem balanceRectangle (a b x u v : ℕ) (hx : 1 ≤ x) (hs : a+b=u+v)
    (ha : a ≤ u) (hu : u ≤ v) : b*(a+1-x) ≤ v*(u+1-x) := by
  by_cases he : x ≤ a+1
  · let j := u-a
    have hleft : b=v+j := by dsimp [j]; omega
    have hright : u+1-x=(a+1-x)+j := by dsimp [j]; omega
    have hcoeff : a+1-x ≤ v := by omega
    calc
      b*(a+1-x) = v*(a+1-x) + j*(a+1-x) := by rw [hleft, Nat.add_mul]
      _ ≤ v*(a+1-x) + j*v := Nat.add_le_add_left (Nat.mul_le_mul_left j hcoeff) _
      _ = v*(u+1-x) := by rw [hright]; ring
  · rw [show a+1-x=0 by omega, mul_zero]
    exact Nat.zero_le _

def balancedTwo (n d : ℕ) : ℕ := 2*((n+1)/2)*(n/2+1-(d ⌈/⌉ 2))

/-- Every split over an even-degree field is dominated by degree two at its balanced split. -/
theorem evenFieldBound (n d m a b : ℕ) (hm : 2 ≤ m) (heven : m%2=0)
    (hd : 1 ≤ d) (hab : a ≤ b) (hdim : m*(a+b)=2*n) :
    m*b*(a+1-(d ⌈/⌉ m)) ≤ balancedTwo n d := by
  let h := m/2
  let delta := d ⌈/⌉ m
  let x := d ⌈/⌉ 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hm2 : m=2*h := by dsimp [h]; omega
  have hsplit : h*a+h*b=n := by
    have heq : 2*(h*a+h*b)=2*n := calc
      _ = m*(a+b) := by rw [hm2]; ring
      _ = _ := hdim
    omega
  have hdist : d ≤ m*delta := (ceilDiv_le_iff_le_mul (by omega : 0 < m)).mp le_rfl
  have hx : 1 ≤ x := by dsimp [x]; rw [Nat.ceilDiv_eq_add_pred_div]; omega
  have hxdelta : x ≤ h*delta := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).mpr
    simpa only [hm2, Nat.mul_assoc] using hdist
  have hcoeff : a+1-delta ≤ h*a+1-x := by
    by_cases hda : delta ≤ a
    · have hsum : delta+(a-delta)=a := by omega
      have hprod : h*delta+h*(a-delta)=h*a := by rw [← Nat.mul_add, hsum]
      have hmono := Nat.mul_le_mul_right (a-delta) hh
      rw [one_mul] at hmono
      omega
    · omega
  have hab' := Nat.mul_le_mul_left h hab
  have hbalanced := balanceRectangle (h*a) (h*b) x (n/2) ((n+1)/2) hx (by omega)
    (by omega) (by omega)
  calc
    m*b*(a+1-(d ⌈/⌉ m)) = 2*(h*b*(a+1-delta)) := by
      change m*b*(a+1-delta) = 2*(h*b*(a+1-delta))
      rw [hm2]; ring
    _ ≤ 2*(h*b*(h*a+1-x)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (h*b) hcoeff)
    _ ≤ 2*(((n+1)/2)*(n/2+1-x)) := Nat.mul_le_mul_left 2 hbalanced
    _ = balancedTwo n d := by unfold balancedTwo; rw [Nat.mul_assoc]

theorem balancedTwoEven (n d k : ℕ) (hdist : d+k=n) (he : n%2=0) :
    balancedTwo n d = n*(k/2+1) := by
  unfold balancedTwo
  rw [Nat.ceilDiv_eq_add_pred_div, show 2*((n+1)/2)=n by omega]
  congr 1
  omega

theorem balancedTwoOdd (n d k : ℕ) (hdist : d+k=n) (ho : n%2=1) :
    balancedTwo n d = (n+1)*((k+1)/2) := by
  unfold balancedTwo
  rw [Nat.ceilDiv_eq_add_pred_div, show 2*((n+1)/2)=n+1 by omega]
  congr 1
  omega

def threshold (n k : ℕ) : ℕ :=
  if k=1 ∧ n%2=1 then n+1 else if k=2 ∧ n%2=0 then 2*n else (n-1)*k+1

/-- The two exceptional exponents and the ordinary bound for the balanced rectangle. -/
theorem balancedThreshold (n d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hdist : d+k=n) :
    balancedTwo n d ≤ threshold n k := by
  have hn : 1 ≤ n := by omega
  by_cases he : n%2=0
  · rw [balancedTwoEven n d k hdist he]
    by_cases hk1 : k=1
    · subst k
      simp [threshold, he]; omega
    by_cases hk2 : k=2
    · subst k
      simp [threshold, he, Nat.mul_comm]
    have hc : k/2+1 ≤ k-1 := by omega
    simp only [threshold, hk1, hk2, false_and, ite_false]
    apply (Nat.mul_le_mul_left n hc).trans
    zify [hk, hn] at hdist ⊢
    nlinarith
  · have ho : n%2=1 := by omega
    rw [balancedTwoOdd n d k hdist ho]
    by_cases hk1 : k=1
    · simp [threshold, hk1, ho]
    simp only [threshold, hk1, he, false_and, and_false, ite_false]
    by_cases hk2 : k=2
    · subst k
      omega
    have hn4 : 4 ≤ n := by omega
    have hk3 : 3 ≤ k := by omega
    have hprod : 2 ≤ (n-3)*(k-1) := by
      exact Nat.mul_le_mul (by omega : 1 ≤ n-3) (by omega : 2 ≤ k-1)
    have hsum : (n+1)*(k+1) ≤ 2*((n-1)*k+1) := by
      have hn3 : 3 ≤ n := by omega
      zify [hn3, hn, hk] at hprod ⊢
      nlinarith
    have htwo : 2*((k+1)/2) ≤ k+1 := by omega
    have hfinal : 2*((n+1)*((k+1)/2)) ≤ 2*((n-1)*k+1) := calc
      _ = (n+1)*(2*((k+1)/2)) := by ring
      _ ≤ (n+1)*(k+1) := Nat.mul_le_mul_left (n+1) htwo
      _ ≤ _ := hsum
    omega

/-- The rank-one singular expression realizes the ordinary arithmetic bound. -/
theorem singularRankOne (n k : ℕ) :
    min (1*1) (1*(k+1)) + (n-1)*(k+1-1) = (n-1)*k+1 := by
  simp [Nat.add_comm]

/-- Exact arithmetic envelope, without asserting existence of a code at any of these sizes. -/
theorem arithmeticEnvelope (n d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hdist : d+k=n) :
    max ((n-1)*k+1) (balancedTwo n d) = threshold n k := by
  by_cases h1 : k=1 ∧ n%2=1
  · rcases h1 with ⟨rfl, ho⟩
    have heq : balancedTwo n d = n+1 := by simpa using balancedTwoOdd n d 1 hdist ho
    rw [heq, threshold, ite_eq_left ⟨rfl, ho⟩, max_eq_right (by omega)]
  by_cases h2 : k=2 ∧ n%2=0
  · rcases h2 with ⟨rfl, he⟩
    have heq : balancedTwo n d = 2*n := by simpa [Nat.mul_comm] using balancedTwoEven n d 2 hdist he
    rw [heq, threshold, ite_eq_right h1, ite_eq_left ⟨rfl, he⟩, max_eq_right (by omega)]
  have hbal := balancedThreshold n d k hd hk hdist
  simp only [threshold, ite_eq_right h1, ite_eq_right h2] at hbal ⊢
  exact max_eq_left hbal

#print axioms singularSmallIdentity
#print axioms singularBound
#print axioms oddFieldBound
#print axioms balanceRectangle
#print axioms evenFieldBound
#print axioms balancedTwoEven
#print axioms balancedTwoOdd
#print axioms balancedThreshold
#print axioms singularRankOne
#print axioms arithmeticEnvelope

end TZHermitianFactors


namespace HermitianFactors

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The two rows of a bordered block matrix on a scalar and a vector. -/
def border (h : V) (l : V →ₗ[F] F) (A B : V →ₗ[F] V) (t : F) :
    F × V →ₗ[F] F × V where
  toFun z := (t * l z.2, (t * z.1) • h + A z.2 + t • B z.2)
  map_add' z w := by
    apply Prod.ext
    · simp [mul_add]
    · simp [mul_add, add_smul, smul_add, add_assoc, add_left_comm]
  map_smul' c z := by
    apply Prod.ext
    · simp [smul_eq_mul, mul_left_comm]
    · simp [smul_add, smul_smul, mul_left_comm, mul_comm t c]

/-- Projection of the nullspace onto the vector component, with its dimension bound.
The range hypothesis is the inclusion of the orthogonal hyperplane in the range of U.
The generalized inverse identity is needed only on that range. -/
theorem border_nullity [FiniteDimensional F V] (h : V) (hh : h ≠ 0)
    (l : V →ₗ[F] F) (U A B : V →ₗ[F] V) (t : F) (ht : t ≠ 0)
    (hU : U h = 0) (hRange : LinearMap.ker l ≤ LinearMap.range U)
    (hInv : ∀ y, U (B (U y)) = U y) :
    Module.finrank F (LinearMap.ker (border h l A B t)) ≤
      Module.finrank F (LinearMap.ker (U.comp A + t • LinearMap.id)) := by
  let K := LinearMap.ker (border h l A B t)
  let D := LinearMap.ker (U.comp A + t • LinearMap.id)
  have rows (z : K) : t * l z.val.2 = 0 ∧
      (t * z.val.1) • h + A z.val.2 + t • B z.val.2 = 0 :=
    ⟨congrArg Prod.fst z.property, congrArg Prod.snd z.property⟩
  let proj : K →ₗ[F] V := (LinearMap.snd F F V).comp K.subtype
  have inside (z : K) : proj z ∈ D := by
    have hz : z.val.2 ∈ LinearMap.ker l := (mul_eq_zero.mp (rows z).1).resolve_left ht
    obtain ⟨y, hy⟩ := hRange hz
    have hB : U (B z.val.2) = z.val.2 := by rw [← hy, hInv]
    have eq := congrArg U (rows z).2
    change U (A z.val.2) + t • z.val.2 = 0
    simpa [map_add, map_smul, hU, hB] using eq
  let g : K →ₗ[F] D := proj.codRestrict D inside
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  apply (injective_iff_map_eq_zero g).mpr
  intro z hz
  have hx : z.val.2 = 0 := congrArg Subtype.val hz
  have eq := (rows z).2
  rw [hx, map_zero, map_zero, smul_zero, add_zero, add_zero] at eq
  have ha : z.val.1 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right hh)).resolve_left ht
  exact Subtype.ext (Prod.ext ha hx)

/-- A singular left factor prevents the translated product from being the
zero operator, even if the product has a large kernel. -/
theorem product_shift_ne_zero (U A : V →ₗ[F] V) (t : F) (ht : t ≠ 0)
    (singular : ¬ Function.Surjective U) :
    U.comp A + t • LinearMap.id ≠ 0 := by
  intro h
  apply singular
  intro y
  have hy : U (A y) + t • y = 0 := LinearMap.congr_fun h y
  refine ⟨(-t⁻¹) • A y, ?_⟩
  rw [map_smul, eq_neg_of_add_eq_zero_left hy, neg_smul, smul_neg,
    neg_neg, ← mul_smul, inv_mul_cancel₀ ht, one_smul]

#print axioms border_nullity
#print axioms product_shift_ne_zero

end HermitianFactors
