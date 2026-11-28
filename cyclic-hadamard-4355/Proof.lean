import Mathlib

namespace HadamardMultiplier

/-- An integral vectorof sum one and squared norm one is a positive point mass. -/
theorem single_point {G : Type*} [Fintype G] (z : G → ℤ)
    (mass : ∑ i, z i=1) (energy : ∑ i, (z i)^2=1) :
    ∃ g, z g=1 ∧ ∀ h, h ≠ g → z h=0 := by
  classical
  have nonneg (i : G) : 0 ≤ z i*(z i-1) := by
    by_cases h : 0 < z i
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have total : (∑ i, z i*(z i-1))=0 := by
    simp_rw [mul_sub,mul_one,← sq]
    rw [Finset.sum_sub_distrib,energy,mass]; decide
  have each (i : G) : z i=0 ∨ z i=1 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp total i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hh with h|h <;> omega
  obtain ⟨g,hg⟩ : ∃ i, z i=1 := by
    by_contra! all
    have zero (i : G) : z i=0 := (each i).resolve_right (all i)
    simp [zero] at mass
  refine ⟨g,hg,?_⟩
  intro h ne
  have rest : ∑ j ∈ Finset.univ.erase g, z j=0 := by
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ g),hg] at mass
    omega
  apply (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => show 0 ≤ z j by rcases each j with H|H <;> omega)).mp rest
  simp [ne]

end HadamardMultiplier


namespace CyclicHadamard9215

variable {R : Type*} [CommRing R]

/-- A Frobenius exponent raises a congruence by one power of its prime. -/
theorem raise_prime_congruence (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (a b : R) (h : (p : R)^j ∣ a - b) :
    (p : R)^(j+1) ∣ a^p - b^p := by
  have hprod : (p : R)^(j+1) ∣ (p : R) * (a - b) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ h
  have hexp : j + 1 ≤ j*p := by
    have htwo := Nat.mul_le_mul_left j hp.two_le
    omega
  have hpow : (p : R)^(j+1) ∣ (a-b)^p := by
    apply (pow_dvd_pow (p : R) hexp).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h p
  simpa only [sub_add_cancel] using hp.dvd_add_pow_sub_pow_of_dvd (a-b) b hpow hprod

/-- Congruent elements modulo p have congruent p^j-th powers modulo p^(j+1). -/
theorem lift_prime_congruence (p : ℕ) (hp : p.Prime) (a b : R)
    (h : (p : R) ∣ a-b) (j : ℕ) :
    (p : R)^(j+1) ∣ a^(p^j) - b^(p^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simpa only [pow_succ p j, pow_mul] using
      raise_prime_congruence p (j+1) hp (by omega) (a^(p^j)) (b^(p^j)) ih

#print axioms lift_prime_congruence

private theorem iterate_power_period (d b : R) (t k : ℕ)
    (h : d ∣ b^(t+1)-b) : d ∣ b^(t*k+1)-b := by
  induction k with
  | zero => simp
  | succ k ih =>
    convert dvd_add (ih.mul_right (b^t)) h using 1
    rw [show t*(k+1)+1=t*k+1+t by ring, pow_add, pow_succ b t]
    ring

private theorem power_period_multiples (d b : R) (t k : ℕ)
    (ht : 0 < t) (h : d ∣ b^(t+1)-b) :
    d ∣ b^(t*(k+1))-b^t := by
  convert (iterate_power_period d b t k h).mul_right (b^(t-1)) using 1
  rw [show t*(k+1)=t*k+1+(t-1) by rw [Nat.mul_add]; omega,
    pow_add, sub_mul]
  congr 1
  rw [← pow_succ', show t-1+1=t by omega]

/-- A Frobenius multiplier preserves all prime-power annihilator relations.
    The map fixes integer scalars. Its two congruences are required only modulo p. -/
theorem multiplier_prime_power (p : ℕ) (hp : p.Prime)
    (T : R →+* R) (r q : ℕ) (hr : 0 < r) (hq : 1 < q)
    (cancel : ∀ x y : R, (p : R)*x = p*y → x=y)
    (frob : ∀ x : R, (p : R) ∣ T x - x^r)
    (fixed : ∀ x : R, (p : R) ∣ x^q - x)
    (s : ℕ) (a b : R) (hab : (p : R)^s ∣ a*b) :
    (p : R)^s ∣ T a * b := by
  induction s generalizing a b with
  | zero => simp
  | succ j ih =>
    let h := p^j
    let t := q-1
    let m := h*t
    have ht : 0<t := by dsimp [t]; omega
    have hq' : t+1=q := by dsimp [t]; omega
    have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) ht
    have periodic : (p : R)^(j+1) ∣ (b^h)^(t+1) - b^h := by
      rw [hq', ← pow_mul, Nat.mul_comm h q, pow_mul]
      exact lift_prime_congruence p hp (b^q) b (fixed b) j
    have f1 := lift_prime_congruence p hp (T b) (b^r) (frob b) j
    have f2 := f1.trans (sub_dvd_pow_sub_pow ((T b)^h) ((b^r)^h) t)
    have f3 := power_period_multiples ((p : R)^(j+1)) (b^h) t (r-1) ht periodic
    rw [show r-1+1=r by omega] at f3
    have commutePowers : ((b^r)^h)^t = (b^h)^(t*r) := by
      simp only [← pow_mul]; congr 1; ring
    rw [commutePowers] at f2
    have combined := dvd_add f2 f3
    rw [sub_add_sub_cancel, ← pow_mul, ← pow_mul] at combined
    obtain ⟨u, hu⟩ := combined
    change (T b)^m - b^m = (p : R)^(j+1)*u at hu
    have hreturn := iterate_power_period (p : R) b t h (by simpa [hq'] using fixed b)
    rw [Nat.mul_comm t h] at hreturn
    obtain ⟨c, hc⟩ := hreturn
    change b^(m+1) - b = (p : R)*c at hc
    obtain ⟨v,hv⟩ := hab
    have drop : (p : R)^j ∣ a*c := by
      refine ⟨v*(b^m-1), cancel _ _ ?_⟩
      rw [pow_succ] at hc
      rw [pow_succ] at hv
      linear_combination (b^m-1)*hv - a*hc
    obtain ⟨w, hw⟩ := ih a c drop
    have mapped := congrArg T hv
    simp only [map_mul, map_pow, map_natCast] at mapped
    refine ⟨b*(T b)^(m-1)*T v - (T a*b)*u - w, ?_⟩
    have recpow : (T b)^(m-1)*(T b)=(T b)^m := by
      rw [← pow_succ, show m-1+1=m by omega]
    rw [pow_succ] at hc
    calc
      T a*b = T a*b*b^m - (p : R)*(T a*c) := by
        linear_combination -(T a) * hc
      _ = b*(T b)^(m-1)*(T a*T b) - T a*b*((T b)^m-b^m) - p*(T a*c) := by
        linear_combination -(T a*b)*recpow
      _ = _ := by rw [mapped, hu, hw, pow_succ]; ring

#print axioms multiplier_prime_power

end CyclicHadamard9215


namespace PerfectBinary

variable {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

def mass (f : G →+ Q) (w : G → ℤ) (r : Q) : ℤ :=
  ∑ x, if f x = r then w x else 0

def corr {S : Type*} [Add S] [Fintype S] (w : S → ℤ) (t : S) : ℤ :=
  ∑ x, w x*w (x+t)

omit [DecidableEq G] in
/-- Pushforward of the cyclic difference counts to any finite quotient. -/
theorem projection (f : G →+ Q) (w : G → ℤ) (t : Q) :
    corr (mass f w) t = mass f (corr w) t := by
  classical
  have push (g : Q → ℤ) : (∑ r, mass f w r*g r) = ∑ x, w x*g (f x) := by
    simp only [mass,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  have translate (x : G) :
      (∑ h:G, if f h=t then w (x+h) else 0) = mass f w (f x+t) := by
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro h
    simp [map_add]
  change (∑ r, mass f w r*mass f w (r+t)) = _
  rw [push]
  calc
    _ = ∑ x:G, w x*(∑ h:G, if f h=t then w (x+h) else 0) := by
      simp_rw [translate]
    _ = ∑ x:G, ∑ h:G, (if f h=t then w x*w (x+h) else 0) := by
      simp only [Finset.mul_sum,mul_ite,mul_zero]
    _ = mass f (corr w) t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      by_cases eq : f h=t <;> simp [eq,corr]

/-- A distinguished zero shift in a difference set projects to the zero
    shift of the quotient; every other residue has the same total. -/
theorem projected_difference (f : G →+ Q) (w : G → ℤ) (m lam gap : ℤ)
    (fibers : ∀ r : Q, (∑ h:G, if f h=r then (1:ℤ) else 0)=m)
    (counts : ∀ h : G, corr w h=lam+(if h=0 then gap else 0)) (r : Q) :
    corr (mass f w) r = m*lam+(if r=0 then gap else 0) := by
  classical
  rw [projection]
  unfold mass
  have each (x : G) :
      (if f x=r then corr w x else 0) =
      (if f x=r then (1:ℤ) else 0)*lam+(if x=0 then (if r=0 then gap else 0) else 0) := by
    by_cases hx : x=0
    · subst x
      by_cases hr : r=0 <;> simp [counts,hr,Ne.symm]
    · by_cases hr : f x=r <;> simp [counts,hx,hr]
  simp_rw [each]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,fibers]
  simp

#print axioms projection
#print axioms projected_difference

omit [DecidableEq G] [Fintype Q] in
theorem fiber_eq (f : G →+ Q) (onto : Function.Surjective f) (r : Q) :
    (∑ h:G, if f h=r then (1:ℤ) else 0) = ∑ h:G, if f h=0 then (1:ℤ) else 0 := by
  obtain ⟨x,hx⟩ := onto r
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro h
  simp [map_sub,hx,sub_eq_zero]


end PerfectBinary


namespace Hadamard4355

open Polynomial
open scoped Polynomial

local instance finitefieldPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem prime_order : orderOf (11 : ZMod 67) = 66 := by
  have hd := orderOf_dvd_of_pow_eq_one (show (11 : ZMod 67) ^ 66 = 1 by decide)
  have hs : ∀ i : Fin 66, i.val ≠ 0 → (11 : ZMod 67) ^ i.val ≠ 1 := by decide
  by_contra h
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd (by decide : 0 < 66) hd) h
  have hn : orderOf (11 : ZMod 67) ≠ 0 := by
    rintro hzero
    simp [hzero] at hd
  exact hs ⟨_, hlt⟩ hn (pow_orderOf_eq_one _)

theorem cyclotomic_irreducible : Irreducible (cyclotomic 67 (ZMod 11)) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide) (dvd_refl _)
  rw [← orderOf_units, natDegree_cyclotomic, Nat.totient_prime (by decide)]
  exact prime_order.symm

private theorem zero_of_cyclotomic_dvd (f : (ZMod 11)[X])
    (hd : cyclotomic 67 (ZMod 11) ∣ f) (hdeg : f.natDegree ≤ 66)
    (hc : f.coeff 0 = 0) : f = 0 := by
  have hn : (cyclotomic 67 (ZMod 11)).natDegree = 66 := by
    rw [natDegree_cyclotomic, Nat.totient_prime (by decide)]
  have he := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le
    (cyclotomic.monic 67 (ZMod 11)) hd (hn ▸ hdeg)
  have h0 := congrArg (fun p : (ZMod 11)[X] => p.coeff 0) he
  simp only [coeff_mul_C, cyclotomic_coeff_zero _ (by decide : 1 < 67), one_mul, hc] at h0
  simpa [← h0] using he

/-- One orientation of the character has all its column coefficients zero. -/
theorem column_annihilation (b c : (ZMod 11)[X])
    (hb : b.natDegree ≤ 66) (hc : c.natDegree ≤ 66)
    (hb0 : b.coeff 0 = 0) (hc0 : c.coeff 0 = 0)
    (hprod : cyclotomic 67 (ZMod 11) ∣ b * c) : b = 0 ∨ c = 0 := by
  rcases cyclotomic_irreducible.prime.dvd_mul.mp hprod with h | h
  · exact Or.inl (zero_of_cyclotomic_dvd _ h hb hb0)
  · exact Or.inr (zero_of_cyclotomic_dvd _ h hc hc0)

/-- The orbit traces cannot have a vanishing character and their required norm. -/
theorem incompatible_trace (x y : ZMod 11) (hzero : x = 0 ∨ y = 0)
    (hnorm : x * y = 9) : False := by
  rcases hzero with h | h <;> simp [h] at hnorm <;>
    exact (by decide : (0 : ZMod 11) ≠ 9) hnorm

#print axioms prime_order
#print axioms cyclotomic_irreducible
#print axioms column_annihilation
#print axioms incompatible_trace

end Hadamard4355


namespace Hadamard4355Fiber

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

abbrev Q := ZMod 67
private def tag (x : Q) : Fin 4 :=
  #[0,1,2,1,3,1,2,3,1,1,2,3,3,2,1,1,2,2,2,2,3,3,1,2,1,1,3,1,2,3,2,3,3,3,3,3,3,2,3,2,1,3,1,1,2,1,3,3,2,2,2,2,1,1,2,3,3,2,1,1,3,2,1,3,1,2,1].getD x.val 0
private def rep (i : Fin 4) : Q := ![0,1,2,4] i
private def counts (i j : Fin 4) : ℤ :=
  ∑ x : Q, if tag x=i ∧ tag (x+1)=j then 1 else 0
private def tab : Fin 4 → Fin 4 → ℤ :=
  ![![0,1,0,0],![1,6,9,6],![0,9,6,7],![0,6,7,9]]
private def weights : Fin 4 → ℤ := ![1,22,22,22]

private theorem table : counts = tab := by
  funext i j
  exact (show ∀ i j, counts i j = tab i j by decide +kernel) i j

private theorem total (v : Fin 4 → ℤ) :
    ∑ x : Q, v (tag x) = ∑ i : Fin 4, weights i * v i := by
  classical
  have num : ∀ i : Fin 4, ((Finset.univ.filter (fun x : Q => tag x = i)).card : ℤ) = weights i := by
    decide +kernel
  calc
    _ = ∑ x : Q, ∑ i : Fin 4, if tag x=i then v i else 0 := by simp
    _ = ∑ i : Fin 4, ∑ x : Q, if tag x=i then v i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [num]

private theorem lag (v : Fin 4 → ℤ) :
    ∑ x : Q, v (tag x) * v (tag (x+1)) = ∑ i, ∑ j, tab i j * v i * v j := by
  rw [← table]
  unfold counts
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2,j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul,one_mul]
  have isolate (j : Fin 4) :
      (∑ i, if tag x=i ∧ tag (x+1)=j then v i*v j else 0) =
        if tag (x+1)=j then v (tag x)*v j else 0 := by
    by_cases h : tag (x+1)=j <;> simp [h]
  simp_rw [isolate]
  simp

private def center (a b c : ℤ) := -1-22*(a+b+c)
private def norm (o a b c : ℤ) := o^2+22*(a^2+b^2+c^2)
private def shift (o a b c : ℤ) := 2*o*a+6*a^2+18*a*b+12*a*c+6*b^2+14*b*c+9*c^2

private theorem check_profiles : ∀ x y z : Fin 27,
    let a : ℤ := x.val-13
    let b : ℤ := y.val-13
    let c : ℤ := z.val-13
    let o := center a b c
    norm o a b c = 4291 → shift o a b c = -65 → o = 65 := by decide +kernel

/-- The actual contracted sum at zero in a multiplier-invariant 67-axis is 65. -/
theorem zero_fiber (f : Q → ℤ) (inv : ∀ x, f (3*x)=f x)
    (mass : ∑ x, f x = -1) (energy : ∑ x, (f x)^2=4291)
    (correlation : ∑ x, f x*f (x+1) = -65) : f 0 = 65 := by
  let v (i : Fin 4) := f (rep i)
  have orbit : ∀ x : Q, ∃ n : Fin 22, (3:Q)^n.val * rep (tag x)=x := by decide +kernel
  have iter (n : ℕ) (x : Q) : f ((3:Q)^n*x)=f x := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ',mul_assoc,inv] using ih
  have eqv (x : Q) : f x = v (tag x) := by
    obtain ⟨n, hn⟩ := orbit x
    simpa only [hn, v] using iter n.val (rep (tag x))
  simp_rw [eqv] at mass energy correlation
  rw [total] at mass
  rw [show (∑ x : Q, v (tag x)^2) = ∑ i : Fin 4, weights i*(v i)^2
    from total (fun i => v i^2)] at energy
  rw [lag] at correlation
  simp [Fin.sum_univ_succ,weights,tab] at mass energy correlation
  let o := v 0
  let a := v 1
  let b := v 2
  let c := v 3
  have hm : center a b c = o := by dsimp [center,o,a,b,c]; linarith
  have he : norm o a b c = 4291 := by dsimp [norm,o,a,b,c]; linarith
  have hs : shift o a b c = -65 := by dsimp [shift,o,a,b,c]; linear_combination correlation
  have small (t : ℤ) (ht : 22*t^2 ≤ 4291) : -13 ≤ t ∧ t ≤ 13 := by
    constructor
    · by_contra! h; have : t ≤ -14 := by omega
      nlinarith [sq_nonneg (t+14)]
    · by_contra! h; have : 14 ≤ t := by omega
      nlinarith [sq_nonneg (t-14)]
  have bound := he
  unfold norm at bound
  have ha := small a (by nlinarith [sq_nonneg o, sq_nonneg b, sq_nonneg c])
  have hb := small b (by nlinarith [sq_nonneg o, sq_nonneg a, sq_nonneg c])
  have hc := small c (by nlinarith [sq_nonneg o, sq_nonneg a, sq_nonneg b])
  let idx (t : ℤ) (ht : -13 ≤ t ∧ t ≤ 13) : Fin 27 :=
    ⟨(t+13).toNat, by omega⟩
  have undo (t : ℤ) (h : -13 ≤ t ∧ t ≤ 13) : ((idx t h).val : ℤ)-13=t := by
    dsimp [idx]
    omega
  have h := check_profiles (idx a ha) (idx b hb) (idx c hc)
  dsimp only at h
  rw [undo a ha, undo b hb, undo c hc, hm] at h
  exact h he hs

#print axioms zero_fiber

end Hadamard4355Fiber


namespace Hadamard4355

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

open Polynomial
open scoped Polynomial

abbrev K := ZMod 11
abbrev Q := ZMod 67
noncomputable abbrev Phi := cyclotomic 67 K
abbrev Extension := AdjoinRoot Phi
local instance fourierPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Irreducible Phi) := ⟨cyclotomic_irreducible⟩

noncomputable def frequency (z : Q) : Extension := (AdjoinRoot.root Phi)^z.val

private theorem root_period : (AdjoinRoot.root Phi)^67 = 1 := by
  have h : AdjoinRoot.mk Phi (X^(67:ℕ)-1) = 0 :=
    AdjoinRoot.mk_eq_zero.2 (cyclotomic.dvd_X_pow_sub_one 67 K)
  simpa only [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] using h

private theorem pow_mod_period {M : Type*} [Monoid M] (a : M) (h : a^67=1) (n : ℕ) :
    a^(n%67) = a^n := by
  conv_rhs => rw [← Nat.mod_add_div n 67]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem frequency_add (u v : Q) : frequency (u+v) = frequency u * frequency v := by
  simp only [frequency,ZMod.val_add,pow_mod_period _ root_period,pow_add]

private noncomputable def coefficientsPoly (b : Q → K) : K[X] :=
  ∑ z, monomial z.val (b z)

private theorem read_coeff (b : Q → K) (z : Q) :
    (coefficientsPoly b).coeff z.val = b z := by
  simp only [coefficientsPoly,finsetSum_coeff,coeff_monomial_apply,(ZMod.val_injective 67).eq_iff]
  simp

private theorem coeffs_deg (b : Q → K) : (coefficientsPoly b).natDegree ≤ 66 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [coefficientsPoly,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro z _
  exact coeff_monomial_of_ne _ (by have := ZMod.val_lt z; omega)

/-- Vanishing at the primitive root forces every column to vanish if the
distinguished coefficient is zero. -/
theorem all_columns_zero (b : Q → K) (b0 : b 0 = 0)
    (h : (∑ z, AdjoinRoot.of Phi (b z) * frequency z) = 0) : ∀ z, b z = 0 := by
  have he : AdjoinRoot.mk Phi (coefficientsPoly b) = 0 := by
    simpa only [coefficientsPoly,map_sum,← C_mul_X_pow_eq_monomial,map_mul,map_pow,
      AdjoinRoot.mk_C,AdjoinRoot.mk_X,frequency] using h
  have hc : (coefficientsPoly b).coeff 0 = 0 := (read_coeff b (0:Q)).trans b0
  have hd := AdjoinRoot.mk_eq_zero.mp he
  have hn : Phi.natDegree = 66 := by
    rw [natDegree_cyclotomic,Nat.totient_prime (by decide)]
  have co := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le
    (cyclotomic.monic 67 K) hd (hn ▸ coeffs_deg b)
  have hconst := congrArg (fun p : K[X] => p.coeff 0) co
  simp only [coeff_mul_C,cyclotomic_coeff_zero _ (by decide : 1 < 67),one_mul,hc] at hconst
  have hpoly : coefficientsPoly b = 0 := by simpa [← hconst] using co
  intro u
  rw [← read_coeff b u,hpoly]
  simp

/-- The Fourier-product identity with both inversion orientations explicit. -/
theorem character_product {A R : Type*} [AddCommGroup A] [Fintype A] [CommRing R]
    (f : A → R) (χ : A → R) (add : ∀ a b, χ (a+b) = χ a * χ b) :
    (∑ x, f x * χ (-x)) * (∑ y, f y * χ y) =
      ∑ h, (∑ x, f x * f (x+h)) * χ h := by
  calc
    _ = ∑ x, ∑ y, (f x * χ (-x)) * (f y * χ y) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x, ∑ h, f x * f (x+h) * χ h := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      apply Fintype.sum_equiv (Equiv.addLeft x)
      intro h
      change f x * f (x+h) * χ h = (f x * χ (-x)) * (f (x+h) * χ (x+h))
      have split : χ (-x) * χ (x+h) = χ h := by rw [← add]; simp
      linear_combination -(f x * f (x+h)) * split
    _ = _ := by simp only [Finset.sum_mul]; rw [Finset.sum_comm]

#print axioms all_columns_zero
#print axioms character_product

abbrev P := ZMod 5
abbrev W := Q × P

def weight (i : P) : K := 3^i.val

theorem weight_add : ∀ i j : P, weight (i+j)=weight i * weight j := by decide +kernel

theorem weight_zero_sum : (∑ i : P, weight i)=0 := by decide +kernel

noncomputable def pairWeight (w : W) : Extension :=
  frequency w.1 * AdjoinRoot.of Phi (weight w.2)

private theorem pair_add (u v : W) : pairWeight (u+v) = pairWeight u * pairWeight v := by
  simp only [pairWeight,Prod.fst_add,Prod.snd_add,frequency_add,weight_add,map_mul]
  ring

def columnValue (f : W → K) (z : Q) : K := ∑ i : P, f (z,i) * weight i

private theorem expand_columns (f : W → K) :
    ∑ w : W, AdjoinRoot.of Phi (f w) * pairWeight w =
      ∑ z : Q, AdjoinRoot.of Phi (columnValue f z) * frequency z := by
  simp only [Fintype.sum_prod_type,columnValue,map_sum,map_mul,Finset.sum_mul,pairWeight]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pair_sum_zero : (∑ w : W, pairWeight w) = 0 := by
  simp only [Fintype.sum_prod_type,pairWeight]
  have zero : (∑ i : P, AdjoinRoot.of Phi (weight i)) = 0 := by rw [← map_sum,weight_zero_sum,map_zero]
  simp_rw [← Finset.mul_sum,zero,mul_zero,Finset.sum_const_zero]

/-- A flat mod-eleven correlation and a constant distinguished fiber force
one orientation of the order-five character to annihilate every fiber. -/
theorem all_fibers_one_orientation (f : W → K) (l c : K)
    (corr : ∀ h : W, ∑ x, f x * f (x+h) = l)
    (constant : ∀ i : P, f (0,i) = c) :
    (∀ z, columnValue f z=0) ∨ (∀ z, columnValue (fun w => f (-w)) z=0) := by
  let ofK := AdjoinRoot.of Phi
  have base (g : W → K) (h : ∀ i : P, g (0,i)=c) : columnValue g 0 = 0 := by
    simp only [columnValue,h,← Finset.mul_sum,weight_zero_sum,mul_zero]
  have zeroprod := character_product (fun w => ofK (f w)) pairWeight pair_add
  have pushed (h : W) : (∑ x, ofK (f x) * ofK (f (x+h))) = ofK l := by
    simp only [← map_mul,← map_sum,corr]
  simp_rw [pushed] at zeroprod
  rw [← Finset.mul_sum,pair_sum_zero,mul_zero] at zeroprod
  rcases mul_eq_zero.mp zeroprod with left | right
  · right
    apply all_columns_zero _ (base _ (by intro i; simpa using constant (-i)))
    rw [← expand_columns]
    refine Eq.trans ?_ left
    apply Fintype.sum_equiv (Equiv.neg W)
    intro w
    simp [ofK]
  · left
    exact all_columns_zero _ (base _ constant) ((expand_columns _).symm.trans right)

#print axioms all_fibers_one_orientation

end Hadamard4355


namespace Hadamard4355

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
local instance tracePrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private def block (z : Q) : Fin 7 :=
  #[0,1,2,3,4,3,5,6,3,1,5,6,6,2,1,1,5,5,2,5,6,4,1,5,1,1,4,3,2,4,2,6,6,4,6,4,4,5,6,5,1,6,3,3,2,3,6,4,2,5,2,2,3,3,5,4,4,2,3,1,4,2,1,6,1,5,3].getD z.val 0
private def seed (i : Fin 7) : Q := ![0,1,2,3,4,6,7] i
private def fold (f : W → ℤ) (i : P) : ℤ := ∑ z, f (z,i)
private def trace6 {R : Type*} [AddCommMonoid R] (f : W → R) (i : P) : R :=
  ∑ j : Fin 6, f (seed j.succ,i)

private theorem fold_formula (f : W → ℤ) (c : ℤ) (fixed : ∀ z i, f (131*z,i)=f (z,i))
    (zero : ∀ i, f (0,i)=c) (i : P) : fold f i = c+11*trace6 f i := by
  have witness : ∀ z : Q, ∃ n : Fin 11, (131:Q)^n.val * seed (block z) = z := by decide +kernel
  have iter (n : ℕ) (z : Q) : f ((131:Q)^n*z,i) = f (z,i) := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ',mul_assoc,fixed] using ih
  have lookup (z : Q) : f (z,i) = f (seed (block z),i) := by
    obtain ⟨n, hn⟩ := witness z
    simpa only [hn] using iter n.val (seed (block z))
  have size : ∀ j : Fin 7, (Finset.univ.filter (fun z : Q => block z=j)).card =
      if j=0 then 1 else 11 := by decide +kernel
  calc
    _ = ∑ z : Q, ∑ j : Fin 7, if block z=j then f (seed j,i) else 0 := by
      simp only [fold,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact Finset.sum_congr rfl (fun z _ => lookup z)
    _ = ∑ j : Fin 7, ((if j=0 then 1 else 11 : ℕ) : ℤ)*f (seed j,i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [size]
    _ = _ := by simp [Fin.sum_univ_succ,seed,zero,trace6]; ring

private theorem trace_norm (f : W → ℤ)
    (fixed : ∀ z i, f (131*z,i)=f (z,i)) (zero : ∀ i, f (0,i)=13)
    (mass : ∑ x, f x = -1)
    (corr : ∀ h : W, (∑ x, f x * f (x+h)) = -13+(if h=0 then 4356 else 0))
    (h : P) : ∑ i, trace6 f i * trace6 f (i+h) = if h=0 then 36 else 0 := by
  let π : W →+ P := AddMonoidHom.snd Q P
  have isolate (u : P → ℤ) (i : P) :
      (∑ j : P, if j=i then u j else 0) = u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  have folded : PerfectBinary.mass π f = fold f := by
    funext i
    simp only [π,PerfectBinary.mass,fold,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun z _ => isolate (fun j => f (z,j)) i)
  have fibers (i : P) : (∑ w : W, if π w=i then (1:ℤ) else 0)=67 := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : Q, ∑ j : P, if j=i then (1:ℤ) else 0) = 67
    simp_rw [isolate (fun _ => 1) i]
    simp [ZMod.card]
  have sumfold : ∑ i, fold f i = -1 := by
    rw [←mass,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  simp_rw [fold_formula f 13 fixed zero] at sumfold
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at sumfold
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat] at sumfold
  have sumtrace : ∑ i, trace6 f i = -6 := by omega
  have shifttrace : ∑ i,trace6 f (i+h) = -6 := by
    exact (Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)).trans sumtrace
  have projected := PerfectBinary.projected_difference π f 67 (-13) 4356 fibers corr h
  rw [folded] at projected
  simp only [PerfectBinary.corr,fold_formula f 13 fixed zero] at projected
  have expand (i : P) :
      (13+11*trace6 f i)*(13+11*trace6 f (i+h)) =
        169+143*trace6 f i+143*trace6 f (i+h)+121*(trace6 f i*trace6 f (i+h)) := by ring
  simp_rw [expand] at projected
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_eq_mul,Nat.cast_ofNat,sumtrace,shifttrace] at projected
  split_ifs at projected ⊢ <;> omega

private theorem trace_character (f : W → K) (zero : ∀ z, columnValue f z = 0) :
    ∑ i, trace6 f i * weight i = 0 := by
  simp only [trace6,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => zero _

private def flip : Fin 6 ≃ Fin 6 where
  toFun := ![2,4,0,5,1,3]
  invFun := ![2,4,0,5,1,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem reflected_trace {R : Type*} [AddCommMonoid R] (f : W → R)
    (fixed : ∀ z i, f (131*z,i)=f (z,i)) (i : P) :
    trace6 (fun w => f (-w)) i=trace6 f (-i) := by
  have ex : ∀ j : Fin 6, ∃ n : Fin 11, (131:Q)^n.val * seed (flip j).succ =
      -seed j.succ := by decide +kernel
  have iter (n : ℕ) (z : Q) : f ((131:Q)^n*z,-i)=f (z,-i) := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ',mul_assoc,fixed] using ih
  apply Fintype.sum_equiv flip
  intro j
  obtain ⟨n,hn⟩ := ex j
  simpa [hn] using iter n.val (seed (flip j).succ)

/-- Original integer conditions on the 335-class quotient are inconsistent. -/
theorem no_quotient_word (f : W → ℤ)
    (fixed : ∀ z i, f (131*z,i)=f (z,i)) (zero : ∀ i, f (0,i)=13)
    (mass : ∑ x, f x = -1)
    (corr : ∀ h : W, (∑ x, f x * f (x+h)) = -13+(if h=0 then 4356 else 0)) : False := by
  let g (x : W) := (f x : K)
  have flat (h : W) : ∑ x, g x*g (x+h) = (-13:K) := by
    have hh := congrArg (fun n : ℤ => (n:K)) (corr h)
    push_cast at hh
    have zz : (4356 : K) = 0 := by decide
    simpa [g,zz] using hh
  have constant (i : P) : g (0,i)=13 := by simp [g,zero]
  have gf (z : Q) (i : P) : g (131*z,i)=g (z,i) := by simp [g,fixed]
  have trace_cast (i : P) : trace6 g i = ((trace6 f i : ℤ) : K) := by simp [trace6,g]
  have tn (h : P) : ∑ i, trace6 g i * trace6 g (i+h) = if h=0 then (36:K) else 0 := by
    have hh := congrArg (fun n : ℤ => (n:K)) (trace_norm f fixed zero mass corr h)
    push_cast at hh
    simpa [trace_cast] using hh
  have prod := character_product (trace6 g) weight weight_add
  simp_rw [tn] at prod
  have base : weight 0=1 := by decide
  simp [ite_mul,base] at prod
  have nz : (36 : K) ≠ 0 := by decide
  rcases all_fibers_one_orientation g (-13) 13 flat constant with hz | hz
  · rw [trace_character g hz,mul_zero] at prod
    exact nz prod.symm
  · have z := trace_character _ hz
    simp_rw [reflected_trace g gf] at z
    have eq : (∑ i,trace6 g i * weight (-i)) = ∑ i, trace6 g (-i) * weight i := by
      apply Fintype.sum_equiv (Equiv.neg P)
      intro i
      simp
    rw [eq,z,zero_mul] at prod
    exact nz prod.symm

#print axioms no_quotient_word

end Hadamard4355


namespace HadamardContracted

variable {M : ℕ} [NeZero M]
local notation "G" => ZMod M
abbrev GroupRing (M : ℕ) (T : Type*) [Semiring T] := AddMonoidAlgebra T (ZMod M)
noncomputable def push (t : ℕ) (T : Type*) [Semiring T] : GroupRing M T →+* GroupRing M T :=
  AddMonoidAlgebra.mapDomainRingHom T (nsmulAddMonoidHom t)
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000

private theorem sum_single_coeff {T : Type*} [Semiring T] (u : GroupRing M T) :
    ∑ i : G, AddMonoidAlgebra.single i (u.coeff i) = u := by
  classical
  ext i
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]

private theorem frobenius (p e : ℕ) [Fact p.Prime] (a : GroupRing M (ZMod p)) :
    a^(p^e) = ∑ i : G, AddMonoidAlgebra.single (((p^e:ℕ):G)*i) (a.coeff i) := by
  have : CharP (GroupRing M (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (GroupRing M (ZMod p))).injective p
  conv_lhs => rw [← sum_single_coeff a]
  rw [sum_pow_char_pow p e]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  exact congrArg (AddMonoidAlgebra.single _) (by simpa only [ZMod.card] using FiniteField.pow_card_pow e (a.coeff i))

private theorem field_action (t p e : ℕ) [Fact p.Prime] (he : ((p^e:ℕ):G)=t)
    (a : GroupRing M (ZMod p)) : push t _ a=a^(p^e) := by
  rw [frobenius,he]
  conv_lhs => arg 2; rw [←sum_single_coeff a]
  simp [push,AddMonoidAlgebra.mapDomainRingHom_apply,nsmul_eq_mul]


private noncomputable def red (d : ℕ) : GroupRing M ℤ →+* GroupRing M (ZMod d) :=
  AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod d))

omit [NeZero M] in
private theorem reduce_push (t d : ℕ) (a : GroupRing M ℤ) :
    red d (push t ℤ a) = push t _ (red d a) :=
  DFunLike.congr_fun (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom
    (Int.castRingHom (ZMod d)) (nsmulAddMonoidHom (α:=G) t)) a

private theorem reduction_kernel (d : ℕ) (a : GroupRing M ℤ) :
    red d a=0 ↔ (d : GroupRing M ℤ) ∣ a := by
  constructor
  · intro h
    have coeff (i : G) : (d:ℤ) ∣ a.coeff i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrArg (fun u : GroupRing M (ZMod d) => u.coeff i) h
    choose v hv using coeff
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v), ?_⟩
    ext i
    rw [AddMonoidAlgebra.coeff_natCast_mul]
    exact hv i
  · rintro ⟨b,rfl⟩
    rw [map_mul, map_natCast]
    have hz : (d : GroupRing M (ZMod d))=0 := by
      simpa only [map_natCast,map_zero] using congrArg
        (algebraMap (ZMod d) (GroupRing M (ZMod d))) (ZMod.natCast_self d)
    rw [hz,zero_mul]

private theorem surj_red (d : ℕ) [NeZero d] (b : GroupRing M (ZMod d)) :
    ∃ a : GroupRing M ℤ, red d a=b := by
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
    (fun i => ((b.coeff i).val : ℤ))), ?_⟩
  ext i
  change ((((b.coeff i).val:ℕ):ℤ):ZMod d)=b.coeff i
  simp

private theorem modulus_lift (t p e j : ℕ) [Fact p.Prime] [NeZero (p^j)]
    (movep : ((p^e:ℕ):G)=t) (returnp : ((p^132:ℕ):G)=1)
    (a b : GroupRing M (ZMod (p^j))) (hab : a*b=0) : push t _ a*b=0 := by
  obtain ⟨A,rfl⟩ := surj_red (p^j) a
  obtain ⟨B,rfl⟩ := surj_red (p^j) b
  rw [←map_mul, reduction_kernel, Nat.cast_pow] at hab
  rw [←reduce_push, ←map_mul, reduction_kernel, Nat.cast_pow]
  have hp : p.Prime := Fact.out
  apply CyclicHadamard9215.multiplier_prime_power p hp (push t ℤ) (p^e) (p^132)
    (pow_pos hp.pos _) (Nat.one_lt_pow (by decide) hp.one_lt) _ _ _ j A B hab
  · intro x y equ
    ext i
    have hc := congrArg (fun u : GroupRing M ℤ => u.coeff i) equ
    simp only [AddMonoidAlgebra.coeff_natCast_mul] at hc
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) hc
  · intro x
    apply (reduction_kernel p _).mp
    rw [map_sub,map_pow, reduce_push, field_action t p e movep,sub_self]
  · intro x
    apply (reduction_kernel p _).mp
    rw [map_sub,map_pow,frobenius p 132,returnp]
    simp only [one_mul,sum_single_coeff,sub_self]

private noncomputable def poly {T : Type*} [Semiring T] (m : G → G) (w : G → T) :
    GroupRing M T := ∑ x, AddMonoidAlgebra.single (m x) (w x)

private theorem corr_product {T : Type*} [CommRing T] (m : G → G) (w z : G → T) :
    poly (fun x => -(m x)) w * poly id z =
    poly id (fun h => ∑ x, w x*z (m x+h)) := by
  classical
  calc
    _ = ∑ x : G, ∑ y : G, AddMonoidAlgebra.single (-(m x)+y) (w x*z y) := by
      simp only [poly,Finset.sum_mul,Finset.mul_sum,AddMonoidAlgebra.single_mul_single,id_eq]
      rw [Finset.sum_comm]
    _ = ∑ x : G, ∑ h : G, AddMonoidAlgebra.single h (w x*z (m x+h)) := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      apply Fintype.sum_equiv (Equiv.addLeft (m x))
      intro h
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [poly,id_eq]
      apply Finset.sum_congr rfl
      intro h _
      exact (map_sum (AddMonoidAlgebra.singleAddHom h) _ _).symm


private theorem mixed_dvd (t p b j : ℕ) [Fact p.Prime] [NeZero (p^j)]
    (movep : ((p^b:ℕ):G)=t) (returnp : ((p^132:ℕ):G)=1)
    (d : ℕ) [NeZero d] (dd : d=p^j) (k lam n : ℤ)
    (nk : k^2=n+(M:ℤ)*lam) (vanish : (n:ZMod d)=0)
    (inv : ZMod d) (cancel : inv*(M:ZMod d)^2=1)
    (e : G ≃ G) (ep : ∀ x,e x=t*x) (w : G → ℤ) (mass : ∑ x,w x=k)
    (corr : ∀ h, (∑ x,w x*w (x+h))=lam+(if h=0 then n else 0)) (h : G) :
    (d:ℤ) ∣ (∑ x,w x*w (t*x+h))-lam := by
  let v (x : G) : ZMod d := (((M:ℤ)*w x-k : ℤ):ZMod d)
  have cent (m : G ≃ G) (s : G) : (∑ x, v x*v (m x+s)) =
      (M:ZMod d)^2 * ((∑ x, w x*w (m x+s) : ℤ):ZMod d) - (M:ZMod d) * (k:ZMod d)^2 := by
    have tr : ∑ x,w (m x+s)=k := by
      rw [←mass]
      exact Fintype.sum_equiv (m.trans (Equiv.addRight s)) _ _ (fun _ => rfl)
    have expand (x : G) : ((M:ℤ)*w x-k)*((M:ℤ)*w (m x+s)-k)=
        (M:ℤ)^2*(w x*w (m x+s)) - ((M:ℤ)*k)*w x - ((M:ℤ)*k)*w (m x+s) + k^2 := by ring
    have zi : (∑ x, ((M:ℤ)*w x-k)*((M:ℤ)*w (m x+s)-k)) =
        (M:ℤ)^2*(∑ x, w x*w (m x+s))-(M:ℤ)*k^2 := by
      simp_rw [expand]
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
          ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,mass,tr]
      simp [ZMod.card]; ring
    have h := congrArg (fun x : ℤ => (x:ZMod d)) zi
    simpa only [v,Int.cast_sum,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast] using h
  have nkd := congrArg (fun x : ℤ => (x:ZMod d)) nk
  push_cast at nkd
  rw [vanish,zero_add] at nkd
  have diag (s : G) : ∑ x, v x*v (x+s)=0 := by
    have eq := cent (Equiv.refl G) s
    simp only [Equiv.refl_apply,corr] at eq
    by_cases hs : s=0 <;> simp [hs,vanish,nkd] at eq ⊢ <;> linear_combination eq
  have prod0 : poly (fun x : G => -x) v * poly id v=0 := by
    change poly (fun x : G => -(id x)) v * poly id v=0
    rw [corr_product]
    simp [poly,diag]
  have lift : push t (ZMod d) (poly (fun x : G => -x) v) * poly id v=0 := by
    subst d
    exact modulus_lift t p b j movep returnp _ _ prod0
  have move : push t (ZMod d) (poly (fun x : G => -x) v)=poly (fun x : G => -((t:G)*x)) v := by
    simp [poly,push,AddMonoidAlgebra.mapDomainRingHom_apply,nsmul_eq_mul]
  rw [move,corr_product (fun x : G => t*x)] at lift
  have component := congrArg (fun u : GroupRing M (ZMod d) => u.coeff h) lift
  simp [poly,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at component
  have eq := cent e h
  simp only [ep] at eq
  rw [component,nkd] at eq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub]
  have zero : (M:ZMod d)^2*(((∑ x,w x*w (t*x+h):ℤ):ZMod d)-(lam:ZMod d))=0 := by
    linear_combination -eq
  calc _ = (inv*(M:ZMod d)^2)*_ := by rw [cancel,one_mul]
       _ = 0 := by rw [mul_assoc,zero,mul_zero]


private def cross (t : ℕ) (w : G → ℤ) (h : G) := ∑ x, w x*w (t*x+h)

private def times (t : ℕ) (u : G) (inv : u*t=1) : G ≃ G where
  toFun x := t*x
  invFun x := u*x
  left_inv x := by change u*((t:G)*x)=x; rw [←mul_assoc,inv,one_mul]
  right_inv x := by change (t:G)*(u*x)=x; rw [←mul_assoc,mul_comm (t:G),inv,one_mul]

private theorem mixed_mass (t : ℕ) (w : G → ℤ) (k : ℤ) (mass : ∑ x,w x=k) :
    ∑ h,cross t w h=k^2 := by
  have tr (s : G) : (∑ h, w (s+h))=k := by
    rw [←mass]; exact Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun _ => rfl)
  simp only [cross]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,tr]
  rw [←Finset.sum_mul,mass,pow_two]

private theorem mixed_corr (t : ℕ) (e : G ≃ G) (et : ∀ x,e x=t*x)
    (w : G → ℤ) (k lam n : ℤ) (mass : ∑ x,w x=k)
    (corr : ∀ h, ∑ x,w x*w (x+h)=lam+(if h=0 then n else 0)) (r : G) :
    (∑ h, cross t w h*cross t w (h+r)) = lam*k^2+n*lam+(if r=0 then n^2 else 0) := by
  obtain ⟨z,hz⟩ := e.surjective r
  rw [et] at hz
  subst r
  have inj : Function.Injective (fun x : G => (t:G)*x) := by
    have h : (fun x : G => (t:G)*x)=e := funext (fun x => (et x).symm)
    rw [h]; exact e.injective
  have pair (x y : G) : (∑ h, w (t*x+h)*w (t*y+(h+t*z))) =
      lam+(if y=x-z then n else 0) := by
    have equival : (t*y+t*z-t*x:G)=0 ↔ y=x-z := by
      rw [sub_eq_zero,←mul_add,inj.eq_iff]
      exact (eq_sub_iff_add_eq : y=x-z ↔ y+z=x).symm
    have hc := corr ((t:G)*y+t*z-t*x)
    simp only [equival] at hc
    rw [←hc]
    apply Fintype.sum_equiv (Equiv.addLeft ((t:G)*x))
    intro h
    simp only [Equiv.coe_addLeft]
    congr 2
    abel
  have expand (h : G) : cross t w h * cross t w (h+t*z) =
      ∑ x,∑ y, w x*w y*(w (t*x+h)*w (t*y+(h+t*z))) := by
    simp only [cross,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x,∑ y, w x*w y*(lam+(if y=x-z then n else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,pair]
    _ = ∑ x, (w x*k*lam+w x*w (x-z)*n) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,mass,mul_ite]
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,mass]
      simp_rw [sub_eq_add_neg]
      rw [corr]
      have tz : (t:G)*z=0 ↔ z=0 := by simpa only [mul_zero] using (inj.eq_iff (a:=z) (b:=0))
      by_cases h : z=0 <;> simp [tz,h] <;> ring

/-- Divide the mixed correlation by its known common divisor. Its quotient
has exact integer mass and a pure (zero off the origin) autocorrelation. -/
private theorem quotient_data (t : ℕ) (e : G ≃ G) (et : ∀ x,e x=t*x)
    (w y : G → ℤ) (k lam n d b : ℤ) (hd : 0<d)
    (factor : n=d*b) (param : k^2=n+(M:ℤ)*lam)
    (mass : ∑ x,w x=k) (corr : ∀ h, ∑ x,w x*w (x+h)=lam+(if h=0 then n else 0))
    (decomp : ∀ h,cross t w h=d*y h+lam) :
    (∑ x,y x)=b ∧ ∀ h,(∑ x,y x*y (x+h))=if h=0 then b^2 else 0 := by
  have sm := mixed_mass t w k mass
  simp_rw [decomp] at sm
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at sm
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at sm
  have ym : d*(∑ i,y i)=d*b := by linarith [factor,param,sm]
  have sy := mul_left_cancel₀ hd.ne' ym
  refine ⟨sy,?_⟩
  intro h
  have eq := mixed_corr t e et w k lam n mass corr h
  have tr : (∑ i,y (i+h))=b :=
    (Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)).trans sy
  have point (i : G) :
      cross t w i*cross t w (i+h)=d^2*(y i*y (i+h))+(d*lam)*y i+(d*lam)*y (i+h)+lam^2 := by
    rw [decomp,decomp]; ring
  simp_rw [point] at eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,sy,tr] at eq
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at eq
  have cancel : d^2*(∑ i,y i*y (i+h))=d^2*(if h=0 then b^2 else 0) := by
    rw [param,factor] at eq
    by_cases h0 : h=0
    · simp only [h0,ite_true] at eq ⊢
      linear_combination eq
    · simp only [h0,ite_false] at eq ⊢
      linear_combination eq
  exact mul_left_cancel₀ (pow_ne_zero 2 hd.ne') cancel


private theorem alignment (t : ℕ) (e : G ≃ G) (et : ∀ x,e x=t*x) (w : G → ℤ)
    (h : G) (a : ℤ) (eng : (∑ x,w x^2)=a) (same : cross t w h=a) :
    ∀ x,w (t*x+h)=w x := by
  have moved : (∑ x,w (t*x+h)^2)=a := by
    rw [←eng]
    apply Fintype.sum_equiv (e.trans (Equiv.addRight h))
    intro x; simp [et]
  have expand (x : G) : (w (t*x+h)-w x)^2=w (t*x+h)^2+w x^2-2*(w x*w (t*x+h)) := by ring
  have van : (∑ x, (w (t*x+h)-w x)^2)=0 := by
    simp_rw [expand]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,moved,eng]
    change a+a-2*cross t w h=0
    rw [same]; ring
  intro x
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w (t*j+h)-w j))).mp van x (Finset.mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)


/-- Integer-valued cyclic counts of order 1089 admit a translate under any
simultaneous power of 3 and 11 satisfying the stated unit conditions. -/
theorem translate_1089 (t a b : ℕ) (u : G) (unit : u*t=1)
    (move3 : ((3^a:ℕ):G)=t) (move11 : ((11^b:ℕ):G)=t)
    (back3 : ((3^132:ℕ):G)=1) (back11 : ((11^132:ℕ):G)=1)
    (v9 : ZMod 9) (v121 : ZMod 121)
    (unit9 : v9*(M:ZMod 9)^2=1) (unit121 : v121*(M:ZMod 121)^2=1)
    (w : G → ℤ) (k lam : ℤ) (param : k^2=1089+(M:ℤ)*lam)
    (mass : ∑ x,w x=k)
    (corr : ∀ h, (∑ x,w x*w (x+h))=lam+(if h=0 then 1089 else 0)) :
    ∃ g, ∀ x, w (t*x+g)=w x := by
  let e := times t u unit
  have div1089 (h : G) : (1089:ℤ) ∣ cross t w h-lam := by
    obtain ⟨x,hx⟩ := mixed_dvd t 3 a 2 move3 back3 9 (by decide) k lam 1089
        param (by decide) v9 unit9 e (fun _ => rfl) w mass corr h
    obtain ⟨y,hy⟩ := mixed_dvd t 11 b 2 move11 back11 121 (by decide) k lam 1089
        param (by decide) v121 unit121 e (fun _ => rfl) w mass corr h
    change (∑ x, w x*w (t*x+h))-lam=9*x at hx
    change (∑ x, w x*w (t*x+h))-lam=121*y at hy
    refine ⟨27*y-2*x,?_⟩
    unfold cross
    linarith
  choose z hz using div1089
  have dec (h : G) : cross t w h=1089*z h+lam := by have h0:=hz h; omega
  obtain ⟨zm,ze⟩ := quotient_data t e (fun _ => rfl) w z k lam 1089 1089 1
    (by decide) (by decide) param mass corr dec
  have zn : (∑ x,z x^2)=1 := by simpa [pow_two] using ze 0
  obtain ⟨c,hc,_⟩ := HadamardMultiplier.single_point z zm zn
  have wn : (∑ x,w x^2)=lam+1089 := by simpa [pow_two] using corr 0
  exact ⟨c,alignment t e (fun _ => rfl) w c (lam+1089) wn (by rw [dec,hc]; ring)⟩

#print axioms translate_1089

end HadamardContracted


namespace Hadamard4355Original

set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

private def moment {M : ℕ} [NeZero M] (w : ZMod M → ℤ) : ZMod M := ∑ x, (w x:ZMod M)*x

private theorem moment_shift {M : ℕ} [NeZero M] (w : ZMod M → ℤ) (k : ℤ)
    (mass : ∑ x, w x=k) (s : ZMod M) :
    moment (fun x => w (x+s)) = moment w-(k:ZMod M)*s := by
  have hs : ∑ x : ZMod M, (w x:ZMod M) = (k:ZMod M) := by rw [←Int.cast_sum,mass]
  have tr := Fintype.sum_equiv (Equiv.addRight s)
    (fun x : ZMod M => (w (x+s):ZMod M)*x) (fun y => (w y:ZMod M)*(y-s))
    (fun i => by simp)
  simpa only [moment,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs] using tr

private theorem fixed_of_moment {M : ℕ} [NeZero M] (w : ZMod M → ℤ) (k : ℤ)
    (mass : ∑ x,w x=k) (mom : moment w=0) (kg : 2*(k:ZMod M)= -1)
    (t u : ZMod M) (unit : u*t=1) (g : ZMod M) (fixed : ∀ x,w (t*x+g)=w x) :
    ∀ x,w (t*x)=w x := by
  let e : ZMod M ≃ ZMod M :=
    { toFun := fun x => t*x+g
      invFun := fun y => u*(y-g)
      left_inv := fun x => by simp [←mul_assoc,unit]
      right_inv := fun x => by simp [←mul_assoc,mul_comm t u,unit] }
  have hs : ∑ x : ZMod M, (w x:ZMod M) = (k:ZMod M) := by rw [←Int.cast_sum,mass]
  have eq : (∑ x, (w x:ZMod M)*(t*x+g))=moment w :=
    Fintype.sum_equiv e _ _ (fun x => by change _ = (w (t*x+g):ZMod M)*(t*x+g); rw [fixed])
  have line (x : ZMod M) : (w x:ZMod M)*(t*x+g)=t*((w x:ZMod M)*x)+(w x:ZMod M)*g := by ring
  simp_rw [line] at eq
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hs] at eq
  change t*moment w+(k:ZMod M)*g=moment w at eq
  rw [mom,mul_zero,zero_add] at eq
  have hg : g=0 := by linear_combination g*kg-2*eq
  simpa [hg] using fixed

private theorem moment_projection {m n : ℕ} [NeZero m] [NeZero n] (φ : ZMod m →+* ZMod n)
    (w : ZMod m → ℤ) :
    moment (PerfectBinary.mass φ.toAddMonoidHom w) = φ (moment w) := by
  classical
  simp only [moment,PerfectBinary.mass,Int.cast_sum,Finset.sum_mul,map_sum,map_mul,map_intCast]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ j : ZMod n, (if φ x=j then (w x:ZMod n)*j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : φ x=j <;> simp [h]
    _ = _ := by simp

private theorem projected_mass {G Q : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (φ : G →+ Q) (w : G → ℤ) :
    ∑ x,PerfectBinary.mass φ w x=∑ x,w x := by
  classical
  simp only [PerfectBinary.mass]
  rw [Finset.sum_comm]
  simp

private theorem fiber_size {m n : ℕ} [NeZero m] [NeZero n]
    (φ : ZMod m →+ ZMod n) (sur : Function.Surjective φ) (r : ℤ)
    (size : (n:ℤ)*r=m) (y : ZMod n) :
    (∑ x : ZMod m, if φ x=y then (1:ℤ) else 0)=r := by
  classical
  have eq := PerfectBinary.fiber_eq φ sur
  have total : (∑ z : ZMod n, ∑ x : ZMod m, if φ x=z then (1:ℤ) else 0)=m := by
    rw [Finset.sum_comm]; simp [ZMod.card]
  simp_rw [eq] at total
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at total
  rw [eq]
  apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne n) : (n:ℤ)≠0)
  exact total.trans size.symm

private theorem move_mass {m : ℕ} [NeZero m] (w : ZMod m → ℤ) (s : ZMod m) :
    ∑ x,w (x+s)=∑ x,w x := Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

private theorem move_corr {m : ℕ} [NeZero m] (w : ZMod m → ℤ) (s h : ZMod m) :
    (∑ x,w (x+s)*w (x+h+s))=∑ x,w x*w (x+h) := by
  apply Fintype.sum_equiv (Equiv.addRight s)
  intro x
  simp [add_right_comm]

private theorem signed_corr {m : ℕ} [NeZero m] (w : ZMod m → ℤ) (k lam n r : ℤ)
    (mass : ∑ x,w x=k) (corr : ∀ h, PerfectBinary.corr w h=lam+(if h=0 then n else 0))
    (h : ZMod m) :
    (∑ x, (2*w x-r)*(2*w (x+h)-r)) =
    4*lam - 4*r*k+(m:ℤ)*r^2+(if h=0 then 4*n else 0) := by
  have mv := (move_mass w h).trans mass
  have expand (x : ZMod m) : (2*w x-r)*(2*w (x+h)-r)=
      4*(w x*w (x+h))-(2*r)*w x-(2*r)*w (x+h)+r^2 := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,mass,mv]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have eq := corr h
  dsimp only [PerfectBinary.corr] at eq
  rw [eq]
  split_ifs <;> ring

private theorem no_projected_counts (v : ZMod 335 → ℤ) (bound : ∀ x, v x≤13)
    (mass : ∑ x,v x=2177)
    (corr : ∀ h, PerfectBinary.corr v h=14144+(if h=0 then 1089 else 0)) : False := by
  classical
  let B := moment v
  let s : ZMod 335 := -2*B
  let w (x : ZMod 335) := v (x+s)
  have wm : ∑ x,w x=2177 := (move_mass v s).trans mass
  have wc (h : ZMod 335) : PerfectBinary.corr w h=14144+(if h=0 then 1089 else 0) :=
    (move_corr v s h).trans (corr h)
  have wb : moment w=0 := by
    rw [show moment w=moment v-(2177:ZMod 335)*s from moment_shift v 2177 mass s]
    change B-2177*(-2*B)=0
    exact (show ∀ a : ZMod 335, a-2177*(-2*a)=0 by decide +kernel) B
  obtain ⟨g,hg⟩ := HadamardContracted.translate_1089 (M:=335) 131 12 84 156
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    7 48 (by decide) (by decide) w 2177 14144 (by decide) wm wc
  have wf (x : ZMod 335) : w (131*x)=w x :=
    fixed_of_moment w 2177 wm wb (by decide) 131 156 (by decide) g hg x
  let E : ZMod 335 ≃+* Hadamard4355.W := ZMod.chineseRemainder (by decide : Nat.Coprime 67 5)
  let φ : ZMod 335 →+* ZMod 67 := (RingHom.fst _ _).comp E.toRingHom
  have onto : Function.Surjective φ := fun z =>
    ⟨E.symm (z,0),show (E (E.symm (z,0))).1=z by rw [E.apply_symm_apply]⟩
  have fb := fiber_size φ.toAddMonoidHom onto 5 (by decide)
  let A := PerfectBinary.mass φ.toAddMonoidHom w
  have am : ∑ z,A z=2177 := (projected_mass φ.toAddMonoidHom w).trans wm
  have ac (h : ZMod 67) : PerfectBinary.corr A h=70720+(if h=0 then 1089 else 0) :=
      PerfectBinary.projected_difference φ.toAddMonoidHom w 5 14144 1089 fb wc h
  have ab : moment A=0 := by rw [moment_projection φ w,wb,map_zero]
  obtain ⟨c,hc⟩ := HadamardContracted.translate_1089 (M:=67) 3 1 51 45
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    4 111 (by decide) (by decide) A 2177 70720 (by decide) am ac
  have af := fixed_of_moment A 2177 am ab (by decide) 3 45 (by decide) c hc
  let H (z : ZMod 67) := 2*A z-65
  have hm : ∑ z,H z= -1 := by
    simp [H,Finset.sum_sub_distrib,←Finset.mul_sum,am,ZMod.card]
  have ha (h : ZMod 67) := signed_corr A 2177 70720 1089 65 am ac h
  have he : ∑ z, (H z)^2=4291 := by simpa [H,pow_two] using ha 0
  have hl : ∑ z, H z*H (z+1)= -65 := by
    simpa [H,show (1:ZMod 67)≠0 by decide] using ha 1
  have ho := Hadamard4355Fiber.zero_fiber H (fun z => by simp [H,af]) hm he hl
  change 2*A 0-65=65 at ho
  have az : A 0=65 := by omega
  let gap (x : ZMod 335) : ℤ := if φ x=0 then 13-w x else 0
  have gap_pos (x : ZMod 335) : 0≤gap x := by
    dsimp [gap,w]; split_ifs <;> first | exact sub_nonneg.mpr (bound _) | decide
  have gap_sum : ∑ x,gap x=0 := by
    have term (x : ZMod 335) : gap x = 13*(if φ x=0 then (1:ℤ) else 0) -
        (if φ x=0 then w x else 0) := by simp [gap]; split_ifs <;> simp
    simp_rw [term]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    change 13*(∑ x, if φ.toAddMonoidHom x=0 then (1:ℤ) else 0)-A 0=0
    rw [fb,az]; decide
  have full (x : ZMod 335) (hx : φ x=0) : w x=13 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => gap_pos j)).mp gap_sum x (by simp)
    simp [gap,hx] at hz
    omega
  let F (x : Hadamard4355.W) := 2*w (E.symm x)-13
  apply Hadamard4355.no_quotient_word F
  · intro z i
    have mulE : E ((131:ZMod 335)*E.symm (z,i))=(131*z,i) := by
      rw [map_mul,E.apply_symm_apply,map_ofNat]
      change ((131:ZMod 67)*z,(131:ZMod 5)*i)=(131*z,i)
      rw [show (131:ZMod 5)=1 by decide,one_mul]
    dsimp [F]
    rw [←mulE,E.symm_apply_apply,wf]
  · intro i
    have zero : φ (E.symm (0,i))=0 := by change (E (E.symm (0,i))).1=0; simp
    dsimp [F]
    rw [full _ zero]
    decide
  · rw [show (∑ x,F x) = ∑ x : ZMod 335, (2*w x-13) from
       Fintype.sum_equiv E.symm.toEquiv F (fun y => 2*w y-13) (fun _ => rfl)]
    simp [Finset.sum_sub_distrib,←Finset.mul_sum,wm,ZMod.card]
  · intro h
    have ee := Fintype.sum_equiv E.symm.toEquiv (fun x => F x*F (x+h))
      (fun y => (2*w y-13)*(2*w (y+E.symm h)-13))
      (by intro x; simp [F])
    have eq := signed_corr w 2177 14144 1089 13 wm wc (E.symm h)
    rw [ee,eq]
    have iffzero : E.symm h=0 ↔ h=0 := by simp
    by_cases hz : h=0
    · norm_num [hz]
    · norm_num [hz,mt iffzero.mp hz]

/-- There is no cyclic difference set with the 4355-row parameters. -/
theorem no_difference_set (D : Finset (ZMod 4355)) (size : D.card=2177)
    (counts : ∀ h : ZMod 4355, h≠0 →
      (∑ x : ZMod 4355, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=1088) : False := by
  classical
  let w (x : ZMod 4355) : ℤ := if x∈D then 1 else 0
  have wm : ∑ x, w x=2177 := by simp [w,size]
  have wc (h : ZMod 4355) : PerfectBinary.corr w h=1088+(if h=0 then 1089 else 0) := by
    by_cases eq : h=0
    · subst h
      have idem (x : ZMod 4355) : w x*w x=w x := by by_cases hx : x∈D <;> simp [w,hx]
      simp [PerfectBinary.corr,idem,wm]
    · simp only [eq,↓reduceIte,add_zero]
      rw [←counts h eq]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈D <;> by_cases hy : x+h∈D <;> simp [w,hx,hy]
  have factor : 335 ∣ 4355 := by decide
  let φ : ZMod 4355 →+ ZMod 335 := (ZMod.castHom factor _).toAddMonoidHom
  have fibers := fiber_size φ (ZMod.castHom_surjective factor) 13 (by decide)
  let v := PerfectBinary.mass φ w
  have vb (t : ZMod 335) : v t≤13 := by
    dsimp [v,PerfectBinary.mass]
    rw [←fibers t]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : φ x=t <;> by_cases hy : x∈D <;> simp [w,hx,hy]
  exact no_projected_counts v vb ((projected_mass φ w).trans wm)
    (PerfectBinary.projected_difference φ w 13 1088 1089 fibers wc)

/-- Conversely, an ideal sign sequence would supply exactly the smaller
    difference set used in the existence question. -/
theorem difference_set_from_ideal (f : ZMod 4355 → ℤ) (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : ZMod 4355, h≠0 → ∑ x, f x*f (x+h)= -1) :
    ∃ D : Finset (ZMod 4355), D.card=2177 ∧ ∀ h : ZMod 4355, h≠0 →
      (∑ x : ZMod 4355, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=1088 := by
  classical
  have full (h : ZMod 4355) : (∑ x,f x*f (x+h))= -1+(if h=0 then 4356 else 0) := by
    by_cases hh : h=0
    · have idem (x : ZMod 4355) : f x*f x=1 := by rcases signs x with hx|hx <;> rw [hx] <;> decide
      simp [hh,idem,ZMod.card]
    · simp [hh,corr]
  have translated (g : ZMod 4355 → ℤ) (p : ZMod 4355) : (∑ x,g (x+p))=∑ x,g x :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ (by intros; rfl)
  have sums : (∑ x, f x)^2=1 := by
    calc
      _ = ∑ h, ∑ x, f x*f (x+h) := by
        rw [Finset.sum_comm]
        have each (x : ZMod 4355) : (∑ h, f (x+h))=∑ h,f h :=
          Fintype.sum_equiv (Equiv.addLeft x) _ _ (by intros; rfl)
        simp_rw [← Finset.mul_sum,each]
        rw [← Finset.sum_mul,pow_two]
      _ = _ := by simp_rw [full]; simp [Finset.sum_add_distrib,ZMod.card]
  have choice : (∑ x,f x)=1 ∨ (∑ x,f x)= -1 := by
    have prod : ((∑ x,f x)-1)*((∑ x,f x)+1)=0 := by nlinarith only [sums]
    rcases mul_eq_zero.mp prod with hh|hh <;> omega
  let a (x : ZMod 4355) := if (∑ y,f y)=1 then f x else -f x
  have amass : ∑ x,a x=1 := by rcases choice with hh|hh <;> simp [a,hh]
  have asign (x : ZMod 4355) : a x=1 ∨ a x= -1 := by
    rcases choice with hh|hh <;> rcases signs x with hx|hx <;> simp [a,hh,hx]
  have acorr (h : ZMod 4355) (hn : h≠0) : ∑ x,a x*a (x+h)= -1 := by
    rcases choice with hh|hh <;> simpa [a,hh] using corr h hn
  let D := Finset.univ.filter (fun x => a x= -1)
  let w (x : ZMod 4355) : ℤ := if x∈D then 1 else 0
  have rel (x : ZMod 4355) : a x=1-2*w x := by
    rcases asign x with hh|hh <;> simp [hh,w,D]
  have wm : ∑ x,w x=2177 := by
    simp_rw [rel] at amass
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at amass
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at amass
    omega
  have card : (D.card:ℤ)=2177 := by simpa [w] using wm
  refine ⟨D,by exact_mod_cast card,?_⟩
  intro h hh
  have term (x : ZMod 4355) : a x*a (x+h)=1-2*w x-2*w (x+h)+
      4*(if x∈D ∧ x+h∈D then (1:ℤ) else 0) := by
    rw [rel x,rel (x+h)]
    by_cases hx : x∈D <;> by_cases hy : x+h∈D <;> simp [w,hx,hy]
  have eq := acorr h hh
  simp_rw [term] at eq
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,translated,wm] at eq
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at eq
  omega

#print axioms difference_set_from_ideal

/-- No sequence of 4355 signs has autocorrelation -1 at every nonzero shift. -/
theorem no_ideal_sequence (f : ZMod 4355 → ℤ) (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : ZMod 4355, h ≠ 0 → ∑ x, f x*f (x+h)= -1) : False := by
  obtain ⟨D,card,counts⟩ := difference_set_from_ideal f signs corr
  exact no_difference_set D card counts

#print axioms no_difference_set
#print axioms no_ideal_sequence

end Hadamard4355Original
