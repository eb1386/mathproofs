module
public import Mathlib
@[expose] public section

namespace ChenSOA.RectangularIndexOne

open Finset

abbrev Design (s t m : ℕ) := Fin m → Fin (s^2*t) → Fin s × Fin t

def cell {s t m : ℕ} (D : Design s t m) (i j : Fin m) (r : Fin (s^2*t)) :
    Fin s × Fin t × Fin s := ((D i r).1, (D i r).2, (D j r).1)

/-- Every ordered fine/coarse cell contains exactly one row. -/
def Strength {s t m : ℕ} (D : Design s t m) : Prop :=
  ∀ i j, i ≠ j → ∀ x, (univ.filter fun r => cell D i j r = x).card = 1

private theorem moment {s t m : ℕ} {D : Design s t m} (H : Strength D)
    (i j : Fin m) (hne : i ≠ j) (f : Fin s → ℤ) (g : Fin t → ℤ) (h : Fin s → ℤ) :
    ∑ r, f (D i r).1 * g (D i r).2 * h (D j r).1 =
      (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
  let w : Fin s × Fin t × Fin s → ℤ := fun x => f x.1 * g x.2.1 * h x.2.2
  change ∑ r, w (cell D i j r) = _
  calc
    _ = ∑ x, w x := by
      rw [← sum_fiberwise' univ (cell D i j) w]
      exact sum_congr rfl fun x _ => by simp [H i j hne x]
    _ = _ := by simp [w, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, mul_assoc]

def hit {α : Type*} [DecidableEq α] (x a : α) : ℤ := if x = a then 1 else 0

def a {s t m : ℕ} (D : Design s t m) (v r : Fin (s^2*t)) (i : Fin m) : ℤ :=
  hit (D i r).1 (D i v).1

private def b {s t m : ℕ} (D : Design s t m) (v r : Fin (s^2*t)) (i : Fin m) : ℤ :=
  hit (D i r) (D i v)

/-- Number of factors on which row r has the same coarse level as row v. -/
def agreements {s t m : ℕ} (D : Design s t m) (v r : Fin (s^2*t)) : ℤ := ∑ i, a D v r i

private def fullAgreements {s t m : ℕ} (D : Design s t m) (v r : Fin (s^2*t)) : ℤ := ∑ i, b D v r i

/-- Rows sharing no individual factor's full two-digit level with v. -/
def residual {s t m : ℕ} (D : Design s t m) (v : Fin (s^2*t)) : Finset (Fin (s^2*t)) :=
  univ.filter fun r => ∀ i, D i r ≠ D i v

private theorem fiber_injective {s t m : ℕ} {D : Design s t m} (H : Strength D)
    (i j : Fin m) (hij : i ≠ j) : Function.Injective (cell D i j) := by
  intro r v h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (H i j hij (cell D i j v))
  have hr : r ∈ univ.filter (fun z => cell D i j z = cell D i j v) := by simpa using h
  have hv : v ∈ univ.filter (fun z => cell D i j z = cell D i j v) := by simp
  rw [hx, Finset.mem_singleton] at hr hv
  exact hr.trans hv.symm

private theorem fine_eq {s t m : ℕ} {D : Design s t m} (v r : Fin (s^2*t)) (i : Fin m) :
    b D v r i = hit (D i r).1 (D i v).1 * hit (D i r).2 (D i v).2 := by
  by_cases h : (D i r).1 = (D i v).1 <;> simp [b, hit, Prod.ext_iff,h]

private theorem total_moments {s t m : ℕ} {D : Design s t m} (H : Strength D) (hm : 2 ≤ m)
    (v : Fin (s^2*t)) :
    (∑ r, agreements D v r) = m*((t:ℤ)*s) ∧
    (∑ r, fullAgreements D v r) = m*(s:ℤ) ∧
    (∑ r, (agreements D v r)^2) = m*((t:ℤ)*s)+m*(m-1:ℤ)*t := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have marg (i : Fin m) : (∑ r, a D v r i) = (t:ℤ)*s := by
    obtain ⟨j,hj⟩ := exists_ne i
    have q := moment H i j hj.symm (fun x => hit x (D i v).1) (fun _ => 1) (fun _ => 1)
    simpa [a, hit] using q
  have fine (i : Fin m) : (∑ r, b D v r i) = (s:ℤ) := by
    obtain ⟨j,hj⟩ := exists_ne i
    have q := moment H i j hj.symm (fun x => hit x (D i v).1)
      (fun x => hit x (D i v).2) (fun _ => 1)
    simpa [fine_eq,hit] using q
  have pair (i j : Fin m) : (∑ r, a D v r i * a D v r j) =
      (if j=i then (t:ℤ)*s - t else 0) + t := by
    by_cases h : j=i
    · subst j
      have square (r) : a D v r i * a D v r i = a D v r i := by
        unfold a hit
        split <;> norm_num
      simp_rw [square]
      simpa using marg i
    · have q := moment H i j (Ne.symm h) (fun x => hit x (D i v).1)
        (fun _ => 1) (fun x => hit x (D j v).1)
      simpa [a,hit,h] using q
  constructor
  · unfold agreements
    rw [sum_comm]
    simp [marg]
  constructor
  · unfold fullAgreements
    rw [sum_comm]
    simp [fine]
  · have swap (i : Fin m) : (∑ r, ∑ j, a D v r i * a D v r j) =
        ∑ j, ((if j=i then (t:ℤ)*s - t else 0) + t) := by rw [sum_comm]; simp_rw [pair]
    unfold agreements
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    simp_rw [swap]
    simp [sum_add_distrib]
    ring

private theorem lone {s t m : ℕ} {D : Design s t m} (H : Strength D) (v r : Fin (s^2*t))
    (hr : r ≠ v) (i : Fin m) (hi : D i r = D i v) :
    agreements D v r = 1 ∧ fullAgreements D v r = 1 := by
  have other (j : Fin m) (hj : j ≠ i) : (D j r).1 ≠ (D j v).1 := by
    intro eq
    apply hr
    apply fiber_injective H i j hj.symm
    simp [cell,hi,eq]
  have strong (j : Fin m) (hj : j ≠ i) : D j r ≠ D j v := fun e => other j hj (congrArg Prod.fst e)
  constructor
  · unfold agreements
    rw [sum_eq_single i]
    · simp [a,hit,hi]
    · intro j _ hj
      simp [a,hit,other j hj]
    · simp
  · unfold fullAgreements
    rw [sum_eq_single i]
    · simp [b,hit,hi]
    · intro j _ hj
      simp [b,hit,strong j hj]
    · simp

/-- Cardinality and first two coarse-agreement moments after removing the anchor
and every other row which shares a full two-digit level with it. -/
theorem residual_moments {s t m : ℕ} {D : Design s t m} (H : Strength D) (hm : 2 ≤ m)
    (v : Fin (s^2*t)) :
    ((residual D v).card : ℤ) = (s:ℤ)^2*t - 1 - m*(s-1) ∧
    (∑ r ∈ residual D v, agreements D v r) = m*(s:ℤ)*(t-1) ∧
    (∑ r ∈ residual D v, (agreements D v r)^2) = (t-1:ℤ)*m*(m+s-1) := by
  let P (r : Fin (s^2*t)) := ∀ i, D i r ≠ D i v
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have sel (f : Fin (s^2*t) → ℤ) :
      (∑ r ∈ residual D v, f r) = ∑ r, if P r then f r else 0 := by
    rw [residual, sum_filter]
  have point (r : Fin (s^2*t)) :
      (if P r then (1:ℤ) else 0) = 1-fullAgreements D v r+((m:ℤ)-1)*hit r v ∧
      (if P r then agreements D v r else 0) = agreements D v r-fullAgreements D v r ∧
      (if P r then (agreements D v r)^2 else 0) =
        (agreements D v r)^2-fullAgreements D v r-((m:ℤ)^2-m)*hit r v := by
    by_cases same : r=v
    · subst r
      simp [P, agreements,fullAgreements,a,b,hit]
    · by_cases rem : P r
      · have zero : fullAgreements D v r = 0 := by
          apply sum_eq_zero
          intro i _
          simp [b,hit,rem i]
        simp [rem,same,zero,hit]
      · obtain ⟨i,hi⟩ : ∃ i, D i r = D i v := by simpa [P] using rem
        obtain ⟨h1,h2⟩ := lone H v r same i hi
        simp [rem,same,h1,h2,hit]
  obtain ⟨ha,hb,haa⟩ := total_moments H hm v
  have delta : (∑ r, hit r v) = 1 := by simp [hit]
  constructor
  · calc
      _ = ∑ r ∈ residual D v, (1:ℤ) := by simp
      _ = ∑ r, (1-fullAgreements D v r+((m:ℤ)-1)*hit r v) := by
        rw [sel]; exact sum_congr rfl fun r _ => (point r).1
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,delta,hb]
        simp
        ring
  constructor
  · calc
      _ = ∑ r, (agreements D v r-fullAgreements D v r) := by
        rw [sel]; exact sum_congr rfl fun r _ => (point r).2.1
      _ = _ := by rw [sum_sub_distrib,ha,hb]; ring
  · calc
      _ = ∑ r, ((agreements D v r)^2-fullAgreements D v r-((m:ℤ)^2-m)*hit r v) := by
        rw [sel]; exact sum_congr rfl fun r _ => (point r).2.2
      _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,haa,hb,delta]; ring



/-- Cancelling the row-moment inequality gives the square-root bound. -/
theorem square_bound_of_moments (s t m : ℤ) (hs : 2 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (h : (m*s*(t-1))^2 ≤ (s^2*t - 1 - m*(s-1))*((t-1)*m*(m+s-1))) :
    (m-1)^2 ≤ s^2*t := by
  have pos : 0 < m*(s-1)*(t-1) := by
    have : 0 < s-1 := by omega
    have : 0 < t-1 := by omega
    positivity
  have hprod : 0 ≤ (m*(s-1)*(t-1))*(s^2*t-(m-1)^2) := by
    calc
      0 ≤ (s^2*t - 1 - m*(s-1))*((t-1)*m*(m+s-1)) - (m*s*(t-1))^2 := sub_nonneg.mpr h
      _ = _ := by ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left pos).mp hprod)


/-- The index-one Cauchy bound for every actual array with at least two factors. -/
theorem index_one_bound {s t m : ℕ} {D : Design s t m} (hs : 2 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (H : Strength D) : (m-1:ℤ)^2 ≤ (s:ℤ)^2*t := by
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  let v : Fin (s^2*t) := ⟨0, by positivity⟩
  obtain ⟨hc,h1,h2⟩ := residual_moments H hm v
  have q := sq_sum_le_card_mul_sum_sq (s := residual D v) (f := agreements D v)
  rw [hc,h1,h2] at q
  apply square_bound_of_moments _ _ _ (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hm) q

/-- An integer-valued numerical obstruction that uses the same three residual moments. -/
theorem adjacent_index_one_bound {s t m : ℕ} {D : Design s t m} (hs : 2 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (H : Strength D) (k : ℤ) :
    (2*k+1)*(m*(s:ℤ)*(t-1)) ≤ (t-1:ℤ)*m*(m+s-1) + k*(k+1)*((s:ℤ)^2*t - 1 - m*(s-1)) := by
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  let v : Fin (s^2*t) := ⟨0, by positivity⟩
  let h := agreements D v
  have point (r : Fin (s^2*t)) : 0 ≤ (h r-k)*(h r-(k+1)) := by
    by_cases le : h r ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have term (r : Fin (s^2*t)) : (h r-k)*(h r-(k+1)) = h r^2-(2*k+1)*h r + k*(k+1) := by ring
  have total := Finset.sum_nonneg (s := residual D v) (fun i _ => point i)
  obtain ⟨hc,h1,h2⟩ := residual_moments H hm v
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, h,
    h1, h2, hc] at total
  linarith

#print axioms residual_moments
#print axioms index_one_bound
#print axioms adjacent_index_one_bound

/-- Thirty-three integers of sum 120 have squared sum at least 444. -/
theorem thirty_three_square_sum {ι : Type*} (S : Finset ι) (h : ι → ℤ)
    (hc : (S.card : ℤ) = 33) (ht : (∑ i ∈ S, h i) = 120) :
    444 ≤ ∑ i ∈ S, h i^2 := by
  have point (i : ι) : 0 ≤ (h i-3)*(h i-4) := by
    by_cases le : h i ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have term (i : ι) : (h i-3)*(h i-4) = h i^2-7*h i+12 := by ring
  have total := sum_nonneg (s := S) (fun i _ => point i)
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul, ht, hc] at total
  omega

/-- In a putative 64-run ten-factor array, the 33 residual counts sum to 120
and their squared sum is 390, below the integer minimum of 444. -/
theorem no_ten_factors_on_sixty_four (D : Design 4 4 10) : ¬ Strength D := by
  intro H
  let v : Fin (4^2*4) := 0
  obtain ⟨hc,ht,hs⟩ := residual_moments H (by decide) v
  norm_num at hc ht hs
  have lo := thirty_three_square_sum (residual D v) (agreements D v) hc ht
  omega

#print axioms thirty_three_square_sum
#print axioms no_ten_factors_on_sixty_four

end ChenSOA.RectangularIndexOne

namespace SOA64Witness

/-- The six images of the binary basis vectors, concatenated as four-bit symbols. -/
def factors : Array Nat := #[2196480, 2162820, 2196612, 10873220, 10841476, 15326084, 15294340, 7207556, 7175812]

/-- Each entry concatenates six six-bit images describing an inverse mixed projection. -/
def inverses : Array Nat := #[
  0, 8665497729, 10829758593, 11920806017, 9790099585, 11921072257, 9790365825, 11920552065, 9789845633,
  2172715524, 0, 10829758980, 6670106892, 15195013896, 6671122700, 15192933128, 6672187660, 15193948936,
  2172715653, 8665498245, 0, 14155621322, 7760900431, 14153020362, 7762170191, 14154290122, 7763501391,
  2173246039, 65103171497, 23619630590, 0, 46548982359, 65098510249, 23613113854, 23608452606, 65109688233,
  2173246166, 22495282621, 68358745963, 44418276054, 0, 22489834941, 68352769899, 68364193643, 22483858877,
  2173511287, 47652785049, 57712205294, 57700302318, 47662652313, 0, 29906249335, 47650749337, 57702338030,
  2173511414, 56587603373, 50907839323, 50916903771, 56576482733, 27775543030, 0, 56578538925, 50905783131,
  2172993127, 31010801593, 40265230814, 31005923257, 40255048158, 40250169822, 31020984249, 0, 63997034087,
  2172993254, 39140362653, 34266109819, 39131503005, 34260969339, 34274969467, 39126362525, 61866327782, 0]

def mix (word width input : Nat) : Nat :=
  let part := fun k => if input.testBit k then (word >>> (k*width)) % (2^width) else 0
  part 0 ^^^ part 1 ^^^ part 2 ^^^ part 3 ^^^ part 4 ^^^ part 5

/-- Nine 16-level factors on 64 rows, each value written as its coarse and fine digits. -/
def design (i : Fin 9) (r : Fin 64) : Fin 4 × Fin 4 :=
  let digit := mix factors[i.val]! 4 r.val
  (Fin.ofNat 4 (digit / 4), Fin.ofNat 4 digit)

def cell (i j : Fin 9) (r : Fin 64) : Fin 4 × Fin 4 × Fin 4 :=
  ((design i r).1, (design i r).2, (design j r).1)

def inverse (i j : Fin 9) (x y z : Fin 4) : Fin 64 :=
  Fin.ofNat 64 (mix inverses[9*i.val+j.val]! 6 (16*x.val+4*y.val+z.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000 in
private theorem right_inverse : ∀ i j : Fin 9, i ≠ j → ∀ x y z : Fin 4,
    cell i j (inverse i j x y z) = (x,y,z) := by decide +kernel

/-- Every ordered mixed grid of the displayed 64-run, nine-factor array has index one. -/
theorem index_one : ∀ i j : Fin 9, i ≠ j → ∀ x : Fin 4 × Fin 4 × Fin 4,
    (Finset.univ.filter (fun r => ((design i r).1,(design i r).2,(design j r).1) = x)).card = 1 := by
  intro i j hij x
  have hs : Function.Surjective (cell i j) := by
    rintro ⟨a,b,c⟩
    exact ⟨inverse i j a b c, right_inverse i j hij a b c⟩
  have hi := ((Fintype.bijective_iff_surjective_and_card (cell i j)).2
    ⟨hs, by decide⟩).1
  obtain ⟨r,hr⟩ := hs x
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩, ?_⟩
  exact fun r' h => hi ((Finset.mem_filter.mp h).2.trans hr.symm)

#print axioms index_one

end SOA64Witness


namespace ChenSOA.RectangularIndexOne

/-- The maximum over all arrays on 64 runs with sixteen levels and four coarse
levels per factor. Both directions use the ordered mixed-cell definition. -/
theorem maximum_width_sixty_four :
    IsGreatest {m : ℕ | ∃ D : Design 4 4 m, Strength D} 9 := by
  constructor
  · exact ⟨SOA64Witness.design, SOA64Witness.index_one⟩
  · rintro m ⟨D, hD⟩
    by_contra! tooMany
    let e : Fin 10 ↪ Fin m := Fin.castLEEmb (by omega)
    let R : Design 4 4 10 := fun i => D (e i)
    apply no_ten_factors_on_sixty_four R
    intro i j hij x
    exact hD (e i) (e j) (e.injective.ne hij) x

#print axioms maximum_width_sixty_four

end ChenSOA.RectangularIndexOne

namespace HermitianSOA

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def ordinate (σ : K ≃ₐ[F] K) (h e : K) (P : K × F) : K :=
  h * (P.1 * σ P.1) + e * algebraMap F K P.2

private theorem curve (σ : K ≃ₐ[F] K) (inv : ∀ x, σ (σ x) = x)
    (h e : K) (hh : h + σ h = 1) (he : σ e = -e) (P : K × F) :
    ordinate σ h e P + σ (ordinate σ h e P) = P.1 * σ P.1 := by
  simp only [ordinate, map_add, map_mul, inv, he, AlgEquiv.commutes]
  linear_combination (P.1 * σ P.1) * hh

private theorem tangent (σ : K ≃ₐ[F] K) (inv : ∀ x, σ (σ x) = x)
    (h e : K) (hh : h + σ h = 1) (he : σ e = -e) (he0 : e ≠ 0)
    (P Q : K × F) (hne : P ≠ Q) :
    ordinate σ h e Q - ordinate σ h e P - (Q.1-P.1)*σ P.1 ≠ 0 := by
  intro hz
  have hz' := congrArg σ hz
  simp only [map_sub, map_mul, map_zero, inv] at hz'
  have prod : (Q.1-P.1) * σ (Q.1-P.1) = 0 := by
    rw [map_sub]
    linear_combination (curve σ inv h e hh he P) - (curve σ inv h e hh he Q) + hz + hz'
  have same : Q.1 = P.1 := by
    rcases mul_eq_zero.mp prod with h | h
    · exact sub_eq_zero.mp h
    · exact sub_eq_zero.mp (σ.injective (h.trans (map_zero σ).symm))
  have ord : ordinate σ h e Q = ordinate σ h e P := sub_eq_zero.mp (by simpa [same] using hz)
  simp only [ordinate, same, add_right_inj] at ord
  exact hne (Prod.ext same.symm ((FaithfulSMul.algebraMap_injective F K) ((mul_left_cancel₀ he0 ord).symm)))

def level (σ : K ≃ₐ[F] K) (h e : K) : Option (K × F) → K × K × K → K × K
  | none, (x,y,_) => (y,x)
  | some P, (x,y,z) => (P.1*x + ordinate σ h e P*y + z, x + σ P.1*y)

def grid (σ : K ≃ₐ[F] K) (h e : K) (i j : Option (K × F)) (r : K × K × K) :=
  ((level σ h e i r).1, (level σ h e i r).2, (level σ h e j r).1)

/-- Every ordered mixed projection is a bijection, over any finite field with the
given involution, trace-one element and nonzero trace-zero element. -/
theorem grid_bijective [Finite K] (σ : K ≃ₐ[F] K) (inv : ∀ x, σ (σ x) = x)
    (h e : K) (hh : h + σ h = 1) (he : σ e = -e) (he0 : e ≠ 0)
    (i j : Option (K × F)) (hne : i ≠ j) : Function.Bijective (grid σ h e i j) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y,z⟩ ⟨X,Y,Z⟩ eq
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some Q =>
      simp only [grid, level, Prod.mk.injEq] at eq ⊢
      obtain ⟨rfl, rfl, eq⟩ := eq
      exact ⟨rfl, rfl, by linear_combination eq⟩
  | some P =>
    cases j with
    | none =>
      simp only [grid, level, Prod.mk.injEq] at eq ⊢
      obtain ⟨a, b, rfl⟩ := eq
      have hx : x = X := by linear_combination b
      subst X
      exact ⟨rfl, rfl, by linear_combination a⟩
    | some Q =>
      simp only [grid, level, Prod.mk.injEq] at eq ⊢
      obtain ⟨p,q,r⟩ := eq
      have zero : (ordinate σ h e Q - ordinate σ h e P - (Q.1-P.1)*σ P.1)*(y-Y)=0 := by
        linear_combination r - p - (Q.1-P.1)*q
      have hy := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left
        (tangent σ inv h e hh he he0 P Q (fun v => hne (congrArg some v))))
      subst Y
      have hx : x = X := by linear_combination q
      subst X
      exact ⟨rfl, rfl, by linear_combination p⟩

#print axioms grid_bijective

private theorem trace_parameters (σ : K ≃ₐ[F] K) (inv : ∀ x, σ (σ x) = x) (ne : σ ≠ 1) :
    ∃ h e : K, h + σ h = 1 ∧ σ e = -e ∧ e ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra! all
    exact ne (AlgEquiv.ext all)
  obtain ⟨w, hw⟩ : ∃ w, w + σ w ≠ 0 := by
    by_contra! all
    have one := all (1 : K)
    rw [map_one] at one
    apply ha
    linear_combination (all a) - a*one
  refine ⟨w/(w + σ w), a - σ a, ?_, ?_, sub_ne_zero.mpr (Ne.symm ha)⟩
  · have fixed : σ (w + σ w) = w + σ w := by rw [map_add, inv, add_comm]
    rw [map_div₀, fixed, ← add_div, div_self hw]
  · rw [map_sub, inv]; ring

/-- For a finite field of order t, an index-one SOA on t^6 rows with t^3+1 factors
exists over the alphabet of t² coarse and t² fine symbols. -/
theorem hermitian_attainment (B : Type*) [Field B] [Finite B]
    (p : ℕ) [Fact p.Prime] [CharP B p] :
    let t := Nat.card B
    ∃ D : Fin (t^3 + 1) → Fin (t^6) → Fin (t^2) × Fin (t^2),
      ∀ i j, i ≠ j → ∀ x : Fin (t^2) × Fin (t^2) × Fin (t^2),
        (Finset.univ.filter (fun r => ((D i r).1,(D i r).2,(D j r).1) = x)).card = 1 := by
  classical
  dsimp only
  let L := FiniteField.Extension B p 2
  let : Fintype B := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  have cardL : Fintype.card L = (Nat.card B)^2 :=
    Fintype.card_eq_nat_card.trans (FiniteField.natCard_extension B p 2)
  have groupCard : Fintype.card (L ≃ₐ[B] L) = 2 := FiniteField.card_algEquiv_extension B p 2
  let : Nontrivial (L ≃ₐ[B] L) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [groupCard]; decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : L ≃ₐ[B] L)
  have square : σ^2 = 1 := calc
    _ = σ^(Fintype.card (L ≃ₐ[B] L)) := congrArg (fun n : ℕ => σ^n) groupCard.symm
    _ = 1 := pow_card_eq_one
  have inv (x : L) : σ (σ x) = x := by
    have h := congrFun (congrArg DFunLike.coe square) x
    simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using h
  obtain ⟨h,e,hh,he,he0⟩ := trace_parameters σ inv hσ
  let cols : Option (L × B) ≃ Fin ((Nat.card B)^3+1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_option, Fintype.card_prod, cardL, Fintype.card_eq_nat_card]; ring)
  let rows : (L × L × L) ≃ Fin ((Nat.card B)^6) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, cardL]; ring)
  let digit := Fintype.equivFinOfCardEq cardL
  let D := fun i r => Prod.map digit digit (level σ h e (cols.symm i) (rows.symm r))
  refine ⟨D, ?_⟩
  intro i j hij x
  let out := Equiv.prodCongr digit (Equiv.prodCongr digit digit)
  let proj := fun r => ((D i r).1,(D i r).2,(D j r).1)
  have bij : Function.Bijective proj := out.bijective.comp <|
    (grid_bijective σ inv h e hh he he0 _ _ (fun t => hij (cols.symm.injective t))).comp
      rows.symm.bijective
  obtain ⟨r,hr⟩ := bij.2 x
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩, ?_⟩
  exact fun r' h' => bij.1 ((Finset.mem_filter.mp h').2.trans hr.symm)

#print axioms hermitian_attainment

/-- The sharp Hermitian construction, parameterized directly by a prime power. -/
theorem exists_sharp_prime_power (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    let t := p^k
    ∃ D : Fin (t^3 + 1) → Fin (t^6) → Fin (t^2) × Fin (t^2),
      ∀ i j, i ≠ j → ∀ x : Fin (t^2) × Fin (t^2) × Fin (t^2),
        (Finset.univ.filter (fun r => ((D i r).1,(D i r).2,(D j r).1) = x)).card = 1 := by
  let P := fun t : ℕ => ∃ D : Fin (t^3 + 1) → Fin (t^6) → Fin (t^2) × Fin (t^2),
    ∀ i j, i ≠ j → ∀ x : Fin (t^2) × Fin (t^2) × Fin (t^2),
      (Finset.univ.filter (fun r => ((D i r).1,(D i r).2,(D j r).1) = x)).card = 1
  exact (congrArg P (GaloisField.card p k hk)).mp (hermitian_attainment (GaloisField p k) p)

#print axioms exists_sharp_prime_power

end HermitianSOA

namespace ChenSOA.RectangularIndexOne

/-- For every prime power t, the unrestricted maximum width of an index-one
array on t⁶ rows with t² coarse and t² fine symbols is exactly t³+1. -/
theorem maximum_width_square_prime_power (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    let t := p^k
    IsGreatest {m : ℕ | ∃ D : Design (t^2) (t^2) m, Strength D} (t^3 + 1) := by
  let t := p^k
  change IsGreatest {m : ℕ | ∃ D : Design (t^2) (t^2) m, Strength D} (t^3 + 1)
  have ht : 1 < t := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hk
  have hs : 2 ≤ t^2 := one_lt_pow₀ ht (by decide)
  constructor
  · let P := fun n : ℕ => ∃ D : Fin (t^3+1) → Fin n → Fin (t^2) × Fin (t^2),
      ∀ i j, i ≠ j → ∀ x : Fin (t^2) × Fin (t^2) × Fin (t^2),
        (Finset.univ.filter (fun r => ((D i r).1, (D i r).2, (D j r).1) = x)).card = 1
    change P ((t^2)^2*t^2)
    have hr : (t^2)^2*t^2 = t^6 := by ring
    rw [hr]
    exact HermitianSOA.exists_sharp_prime_power p k hk
  · rintro m ⟨D, H⟩
    by_cases hm : 2 ≤ m
    · have h := index_one_bound hs hs hm H
      push_cast at h
      have powers : ((t:ℤ)^2)^2*(t:ℤ)^2 = ((t:ℤ)^3)^2 := by ring
      rw [powers] at h
      have w := (sq_le_sq₀ (by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega)))
        (by positivity)).mp h
      exact_mod_cast (show (m:ℤ) ≤ (t:ℤ)^3+1 by omega)
    · omega

#print axioms maximum_width_square_prime_power

end ChenSOA.RectangularIndexOne
