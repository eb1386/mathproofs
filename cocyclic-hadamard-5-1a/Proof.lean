import Mathlib

namespace Cocyclic51

abbrev Cyc (p : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod p)

noncomputable def aug (p : ℕ) : Cyc p →+* ZMod p :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _) 1 (fun _ _ => Commute.all _ _)

@[simp] theorem aug_single (p : ℕ) (i c : ZMod p) :
    aug p (AddMonoidAlgebra.single i c) = c := by
  simp [aug]

theorem pow_eq_scalar {p : ℕ} [Fact p.Prime] (x : Cyc p) :
    x ^ p = AddMonoidAlgebra.single 0 (aug p x) := by
  classical
  let scalar : ZMod p →+* Cyc p := AddMonoidAlgebra.singleZeroRingHom
  have hinj : Function.Injective scalar := by
    intro a b hab
    have hab' := congrArg (aug p) hab
    change aug p (AddMonoidAlgebra.single 0 a) = aug p (AddMonoidAlgebra.single 0 b) at hab'
    simpa using hab'
  let : CharP (Cyc p) p := charP_of_injective_ringHom hinj p
  have h : frobenius (Cyc p) p = scalar.comp (aug p) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      change (AddMonoidAlgebra.single (0 : ZMod p) c) ^ p = AddMonoidAlgebra.single 0 _
      simp [AddMonoidAlgebra.single_pow, ZMod.pow_card]
    · intro i
      change (AddMonoidAlgebra.single i (1 : ZMod p)) ^ p = AddMonoidAlgebra.single 0 _
      simp [AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  exact DFunLike.congr_fun h x

theorem unit_of_aug_ne_zero {p : ℕ} [Fact p.Prime] (x : Cyc p) (h : aug p x ≠ 0) :
    IsUnit x := by
  apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
  rw [pow_eq_scalar]
  exact (isUnit_iff_ne_zero.mpr h).map (AddMonoidAlgebra.singleZeroRingHom (R := ZMod p) (M := ZMod p))

#print axioms unit_of_aug_ne_zero

end Cocyclic51

namespace BADOSecond
open Finset

/-- The integer augmentation identity has precisely one factor of p when
p > 3 is prime and w is nonzero modulo p. In particular the two displayed
quadratic factors cannot both reduce to zero. -/
theorem augmentation_choice {p : ℕ} [Fact p.Prime] (hp : 3 < p) (w x y z : ℤ)
    (hw : (w : ZMod p) ≠ 0) (det : w*z = x*y)
    (diag : w^2+x^2+y^2+z^2 = 4*(p:ℤ)) :
    ((w^2 + x^2 : ℤ) : ZMod p) ≠ 0 ∨ ((w^2 + y^2 : ℤ) : ZMod p) ≠ 0 := by
  by_contra! h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2
  have prod : (w^2+x^2)*(w^2+y^2) = 4*(p:ℤ)*w^2 := by
    calc
      _ = w^2*(w^2+x^2+y^2+z^2) + ((x*y)^2-(w*z)^2) := by ring
      _ = _ := by rw [det,diag]; ring
  rw [ha,hb] at prod
  have pos : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have cancel : (p:ℤ)*(a*b) = 4*w^2 := mul_left_cancel₀ pos.ne' (by linear_combination prod)
  have hzero : (4:ZMod p)*(w:ZMod p)^2 = 0 := by
    have e := congrArg (fun k:ℤ => (k:ZMod p)) cancel
    simpa using e.symm
  have four : (4:ZMod p) ≠ 0 := by
    change ((4:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h4
    have le := Nat.le_of_dvd (by decide : 0 < 4) h4
    have prime : p.Prime := Fact.out
    interval_cases p
    norm_num at prime
  exact (mul_ne_zero four (pow_ne_zero _ hw)) hzero

/-- The two off-diagonal Fourier products and the diagonal equation give the
factored equation in any commutative ring, including a modular group ring. -/
theorem factored {R : Type*} [CommRing R] (w x y z wr xr yr zr : R)
    (cross : w*z=x*y) (rev : wr*zr=xr*yr)
    (diag : w*wr+x*xr+y*yr+z*zr=0) : (w*wr+x*xr)*(w*wr+y*yr)=0 := by
  calc
    _ = (w*wr)*(w*wr+x*xr+y*yr+z*zr) + ((x*y)*(xr*yr)-(w*z)*(wr*zr)) := by ring
    _ = 0 := by rw [cross,rev,diag]; ring

theorem norm_factor_zero {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (w x y z : ℤ) (hw : (w : ZMod p) ≠ 0)
    (det : w*z=x*y) (diag : w^2+x^2+y^2+z^2=4*(p:ℤ))
    (A B : R) (aug : R →+* ZMod p) (unit : ∀ v:R, aug v ≠ 0 → IsUnit v)
    (ha : aug A = ((w^2+x^2:ℤ):ZMod p)) (hb : aug B = ((w^2+y^2:ℤ):ZMod p))
    (prod : A*B=0) : A=0 ∨ B=0 := by
  rcases augmentation_choice hp w x y z hw det diag with left | right
  · right
    exact (unit A (ha ▸ left)).mul_right_injective (by simpa using prod)
  · left
    exact (unit B (hb ▸ right)).mul_left_injective (by simpa using prod)

def SignWord {p : ℕ} (w : ZMod p → ℤ) : Prop := ∀ i, w i = 1 ∨ w i = -1
def shiftOne {p : ℕ} [NeZero p] (w : ZMod p → ℤ) : ℤ := ∑ i, w i*w (i+1)

/-- A transition count in a circular binary word gives its autocorrelation
congruence with p modulo four, without any primality assumption. -/
theorem shiftOne_mod_four {p : ℕ} [NeZero p] (w : ZMod p → ℤ) (hs : SignWord w) :
    ∃ a:ℤ, shiftOne w = p - 4*a := by
  let bit (i:ZMod p) : ℤ := if w i = 1 then 0 else 1
  have value (i) : w i = 1-2*bit i := by
    rcases hs i with h|h <;> simp [bit,h]
  have shift : (∑ i:ZMod p, bit (i+1)) = ∑ i, bit i :=
    Equiv.sum_comp (Equiv.addRight (1:ZMod p)) bit
  refine ⟨(∑ i, bit i) - ∑ i, bit i*bit (i+1), ?_⟩
  calc
    shiftOne w = ∑ i:ZMod p, (1-2*bit i-2*bit (i+1)+4*(bit i*bit (i+1))) := by
      apply sum_congr rfl
      intro i _
      rw [value i, value (i+1)]
      ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,shift,sum_const,card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
      ring

theorem shiftOne_bounds {p : ℕ} [NeZero p] (w : ZMod p → ℤ) (hs : SignWord w) :
    -(p:ℤ) ≤ shiftOne w ∧ shiftOne w ≤ (p:ℤ) := by
  have h (i:ZMod p) : -1 ≤ w i * w (i+1) ∧ w i * w (i+1) ≤ 1 := by
    rcases hs i with h|h <;> rcases hs (i+1) with h'|h' <;> rw [h,h'] <;> norm_num
  constructor
  · simpa [shiftOne] using (sum_le_sum fun (i:ZMod p) (_ : i ∈ univ) => (h i).1)
  · simpa [shiftOne] using (sum_le_sum fun (i:ZMod p) (_ : i ∈ univ) => (h i).2)

/-- Equality in positive autocorrelation around a one-step cycle forces a constant word. -/
theorem constant_of_high_shift {p : ℕ} [NeZero p] (w : ZMod p → ℤ) (hs : SignWord w)
    (he : shiftOne w = p) : ∀ i, w i = w 0 := by
  have nonneg (i:ZMod p) : 0 ≤ 1 - w i*w (i+1) := by
    rcases hs i with h|h <;> rcases hs (i+1) with h'|h' <;> rw [h,h'] <;> norm_num
  have zero : ∑ i:ZMod p, (1 - w i*w (i+1)) = 0 := by
    rw [sum_sub_distrib]
    change (∑ _:ZMod p, (1:ℤ)) - shiftOne w = 0
    simp [he]
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp zero
  have next (i:ZMod p) : w (i+1) = w i := by
    have eq := each i (mem_univ _)
    rcases hs i with h|h <;> rcases hs (i+1) with h'|h' <;> rw [h,h'] at eq ⊢ <;> norm_num at *
  have nat_steps (n:ℕ) : w (n:ZMod p) = w 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, next, ih]
  intro i
  simpa using nat_steps i.val

/-- Two non-extremal binary cyclic autocorrelations cannot add to zero modulo
an odd prime p. The first word's row sum precludes the upper extremum. -/
theorem shift_sum_nonzero {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (w v : ZMod p → ℤ) (hw : SignWord w) (hv : SignWord v)
    (small : (∑ i, w i)^2 ≤ 4*(p:ℤ)) :
    ((shiftOne w + shiftOne v : ℤ) : ZMod p) ≠ 0 := by
  intro zero
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  obtain ⟨a,ha⟩ := shiftOne_mod_four w hw
  obtain ⟨b,hb⟩ := shiftOne_mod_four v hv
  obtain ⟨lw,uw⟩ := shiftOne_bounds w hw
  obtain ⟨lv,uv⟩ := shiftOne_bounds v hv
  have prime : p.Prime := Fact.out
  obtain ⟨h,ho⟩ := prime.odd_of_ne_two (by omega)
  have castodd : (p:ℤ) = 2*(h:ℤ)+1 := by exact_mod_cast ho
  have pos : (0:ℤ)<p := by exact_mod_cast prime.pos
  have range : -2 ≤ t ∧ t ≤ 2 := by
    constructor
    · by_contra! bad; nlinarith [mul_pos pos (show (0:ℤ)< -2-t by omega)]
    · by_contra! bad; nlinarith [mul_pos pos (show (0:ℤ)< t-2 by omega)]
  obtain ⟨lt,ut⟩ := range
  interval_cases t <;> try omega
  have eq : shiftOne w = p := by omega
  have all := constant_of_high_shift w hw eq
  have total : (∑ i, w i) = p*w 0 := by
    calc
      _ = ∑ _:ZMod p, w 0 := sum_congr rfl (fun i _ => all i)
      _ = _ := by simp
  rw [total] at small
  have prime5 : 5 ≤ p := by omega
  have big : (5:ℤ) ≤ p := by exact_mod_cast prime5
  rcases hw 0 with s|s <;> rw [s] at small <;> nlinarith [sq_nonneg ((p:ℤ)-5)]

#print axioms augmentation_choice
#print axioms factored
#print axioms norm_factor_zero
#print axioms shiftOne_mod_four
#print axioms constant_of_high_shift
#print axioms shift_sum_nonzero
end BADOSecond

namespace BADOSecond
open Finset Cocyclic51

def reverseWord {p : ℕ} (w : ZMod p → ℤ) (i : ZMod p) : ℤ := w (-i)

def convolution {p : ℕ} [NeZero p] (w v : ZMod p → ℤ) (t : ZMod p) : ℤ :=
  ∑ i, w i * v (t-i)

theorem sum_reverse {p : ℕ} [NeZero p] (w : ZMod p → ℤ) :
    ∑ i, reverseWord w i = ∑ i, w i :=
  Equiv.sum_comp (Equiv.neg (ZMod p)) w

theorem sum_convolution {p : ℕ} [NeZero p] (w v : ZMod p → ℤ) :
    ∑ t, convolution w v t = (∑ i, w i) * (∑ i, v i) := by
  unfold convolution
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (w i * ·) (Equiv.sum_comp (Equiv.subRight i) v)

theorem convolution_reverse {p : ℕ} [NeZero p] (w v : ZMod p → ℤ) (t : ZMod p) :
    convolution (reverseWord w) (reverseWord v) t = convolution w v (-t) := by
  simpa [convolution,reverseWord,sub_eq_add_neg,add_comm] using
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun i => w i * v (-t-i))

noncomputable def word {p : ℕ} [NeZero p] (w : ZMod p → ℤ) : Cyc p :=
  ∑ i, AddMonoidAlgebra.single i (w i : ZMod p)

@[simp] theorem word_coeff {p : ℕ} [NeZero p] (w : ZMod p → ℤ) (i : ZMod p) :
    (word w).coeff i = (w i : ZMod p) := by
  simp [word, Finset.sum_apply', Finsupp.single_apply]

theorem word_aug {p : ℕ} [NeZero p] (w : ZMod p → ℤ) :
    aug p (word w) = ((∑ j, w j : ℤ) : ZMod p) := by
  simp [word]

theorem coeff_product {p : ℕ} [NeZero p] (w v : ZMod p → ℤ) (t : ZMod p) :
    (word w * word v).coeff t = (convolution w v t : ZMod p) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  · simp [convolution,sub_eq_add_neg,add_comm]
  · simp

theorem norm_coeff_minus_one {p : ℕ} [NeZero p] (w : ZMod p → ℤ) :
    (word w * word (reverseWord w)).coeff (-1) = (shiftOne w : ZMod p) := by
  rw [coeff_product]
  simp [convolution,reverseWord,shiftOne,sub_eq_add_neg,add_comm]

theorem nonzero_sum_mod {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (w : ZMod p → ℤ) (hw : SignWord w) (small : (∑ i, w i)^2 ≤ 4*(p:ℤ)) :
    ((∑ i, w i : ℤ) : ZMod p) ≠ 0 := by
  have prime : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    by_contra! bad
    have h : p=4 := by omega
    subst p
    norm_num at prime
  have h5 : (5:ℤ) ≤ p := by exact_mod_cast hp5
  obtain ⟨b,hb⟩ := prime.odd_of_ne_two (by omega)
  have p_odd : (p:ℤ)=2*(b:ℤ)+1 := by exact_mod_cast hb
  let bit (i:ZMod p) : ℤ := if w i = 1 then 0 else 1
  have hsum : (∑ i, w i) = (p:ℤ) - 2 * ∑ i, bit i := by
    calc
      _ = ∑ i, (1 - 2*bit i) := by
        apply sum_congr rfl
        intro i _
        rcases hw i with h|h <;> simp [h,bit]
      _ = _ := by simp [sum_sub_distrib,mul_sum]
  intro zero
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have kne : k ≠ 0 := by intro he; subst k; simp at hk; omega
  have large : 1 ≤ k^2 := by
    rcases lt_or_gt_of_ne kne with h|h
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show k+1≤0 by omega) (show k-1≤0 by omega)]
    · nlinarith [mul_nonneg (show 0≤k-1 by omega) (show 0≤k+1 by omega)]
  rw [hk,mul_pow] at small
  nlinarith [mul_nonneg (sq_nonneg (p:ℤ)) (sub_nonneg.mpr large),sq_nonneg ((p:ℤ)-5)]

/-- The two exact integer convolution identities forced by the second block
array contradict binary entries for every prime p > 3. -/
theorem no_words {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (w x y z : ZMod p → ℤ) (hw : SignWord w) (hx : SignWord x) (hy : SignWord y)
    (_hz : SignWord z)
    (cross : ∀ t, convolution w z t = convolution x y t)
    (diag : ∀ t, convolution w (reverseWord w) t + convolution x (reverseWord x) t +
      convolution y (reverseWord y) t + convolution z (reverseWord z) t =
        if t=0 then 4*(p:ℤ) else 0) : False := by
  classical
  let tot (v : ZMod p → ℤ) := ∑ i, v i
  have row_cross : tot w*tot z = tot x*tot y := by
    simpa [tot,sum_convolution] using sum_congr (s₁ := univ) rfl (fun i _ => cross i)
  have row_diag : (tot w)^2+(tot x)^2+(tot y)^2+(tot z)^2 = 4*(p:ℤ) := by
    simpa [tot,sum_add_distrib,sum_convolution,sum_reverse,pow_two] using
      sum_congr (s₁ := univ) rfl (fun i _ => diag i)
  have small : (tot w)^2 ≤ 4*(p:ℤ) := by
    nlinarith [sq_nonneg (tot x),sq_nonneg (tot y),sq_nonneg (tot z)]
  let nrm (v : ZMod p → ℤ) := word v * word (reverseWord v)
  have modular (a b c d : ZMod p → ℤ) (eq : ∀ t, convolution a b t = convolution c d t) :
      word a * word b = word c * word d := by
    ext t
    rw [coeff_product,coeff_product,eq]
  have hdiag : nrm w + nrm x + nrm y + nrm z = 0 := by
    ext t
    have e := congrArg (fun a:ℤ => (a:ZMod p)) (diag t)
    split_ifs at e <;> simpa [nrm,coeff_product] using e
  have rev : word (reverseWord w)*word (reverseWord z) =
      word (reverseWord x)*word (reverseWord y) :=
    modular _ _ _ _ (fun t => by rw [convolution_reverse,convolution_reverse,cross])
  have prod : (nrm w+nrm x)*(nrm w+nrm y)=0 :=
    factored _ _ _ _ _ _ _ _ (modular _ _ _ _ cross) rev hdiag
  have aug_pair (v : ZMod p → ℤ) : aug p (nrm w+nrm v) =
      (((tot w)^2+(tot v)^2:ℤ):ZMod p) := by
    simp [nrm,tot,word_aug,sum_reverse,pow_two]
  have nonzero (v : ZMod p → ℤ) (hs : SignWord v) : nrm w+nrm v ≠ 0 := by
    intro h
    have e := congrArg (fun u:Cyc p => u.coeff (-1)) h
    apply shift_sum_nonzero hp w v hw hs small
    simpa [nrm,norm_coeff_minus_one] using e
  exact (norm_factor_zero hp _ _ _ _ (nonzero_sum_mod hp w hw small) row_cross row_diag
    _ _ (aug p) unit_of_aug_ne_zero (aug_pair x) (aug_pair y) prod).elim
    (nonzero x hx) (nonzero y hy)

#print axioms coeff_product
#print axioms norm_coeff_minus_one
#print axioms nonzero_sum_mod
#print axioms no_words
end BADOSecond

namespace Cocyclic51

open Finset

variable {p : ℕ} [Fact p.Prime]

abbrev Word (p : ℕ) := ZMod p → ℤ
abbrev Blocks (p : ℕ) := Fin 4 → Fin 4 → Word p

def rev (f : Word p) (i : ZMod p) := f (-i)
def conv (f g : Word p) (t : ZMod p) := ∑ i, f i * g (t-i)

def second (w x y z : Word p) : Blocks p :=
  ![![w,x,y,z], ![x,-w,z,-y], ![rev y,rev z,-rev w,-rev x], ![rev z,-rev y,-rev x,rev w]]

def blockMatrix (B : Blocks p) : Matrix (Fin 4 × ZMod p) (Fin 4 × ZMod p) ℤ :=
  fun i j => B i.1 j.1 (j.2-i.2)

theorem gram_entry (B : Blocks p) (a b : Fin 4) (t : ZMod p) :
    ((blockMatrix B)*(blockMatrix B).transpose) (a,0) (b,t) =
      ∑ j, conv (B a j) (rev (B b j)) t := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockMatrix, conv, rev]

theorem conv_comm (f g : Word p) (t : ZMod p) : conv f g t = conv g f t := by
  classical
  unfold conv
  apply Fintype.sum_equiv (Equiv.subLeft t)
  intro i
  simp [mul_comm]

@[simp] theorem rev_neg (f : Word p) : rev (-f) = -rev f := rfl
@[simp] theorem rev_rev (f : Word p) : rev (rev f) = f := by ext i; simp [rev]
@[simp] theorem conv_neg (f g : Word p) (t : ZMod p) : conv f (-g) t = -conv f g t := by
  simp [conv, Finset.sum_neg_distrib]

theorem second_gram_equations (w x y z : Word p)
    (h : (blockMatrix (second w x y z)) * (blockMatrix (second w x y z)).transpose =
      ((4*(p:ℤ)) • (1 : Matrix (Fin 4 × ZMod p) (Fin 4 × ZMod p) ℤ))) :
    (∀ t, conv w z t = conv x y t) ∧
    (∀ t, conv w (rev w) t + conv x (rev x) t +
      conv y (rev y) t + conv z (rev z) t = if t=0 then 4*(p:ℤ) else 0) := by
  constructor
  · intro t
    have he := congrFun (congrFun h ((0 : Fin 4),(0 : ZMod p))) ((3 : Fin 4),t)
    rw [gram_entry] at he
    simp [second, Fin.sum_univ_four] at he
    rw [conv_comm y x t, conv_comm z w t] at he
    omega
  · intro t
    have he := congrFun (congrFun h ((0 : Fin 4),(0 : ZMod p))) ((0 : Fin 4),t)
    rw [gram_entry] at he
    by_cases ht : t=0
    · subst t
      simpa [second, Fin.sum_univ_four, Matrix.one_apply] using he
    · simpa [second, Fin.sum_univ_four, Matrix.one_apply, Ne.symm ht, ht] using he

#print axioms second_gram_equations
end Cocyclic51

namespace Cocyclic51

/-- The second array in Conjecture 5.1(a) fails the Hadamard Gram equation
for every prime block length greater than three and every choice of binary circulants. -/
theorem no_second_array {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (w x y z : ZMod p → ℤ)
    (hw : BADOSecond.SignWord w) (hx : BADOSecond.SignWord x)
    (hy : BADOSecond.SignWord y) (hz : BADOSecond.SignWord z) :
    (blockMatrix (second w x y z)) * (blockMatrix (second w x y z)).transpose ≠
      (4*(p:ℤ)) • (1 : Matrix (Fin 4 × ZMod p) (Fin 4 × ZMod p) ℤ) := by
  intro gram
  obtain ⟨cross, diag⟩ := second_gram_equations w x y z gram
  exact BADOSecond.no_words hp w x y z hw hx hy hz cross diag

#print axioms no_second_array

end Cocyclic51
