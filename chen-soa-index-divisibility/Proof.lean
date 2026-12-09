module
public import Mathlib
@[expose] public section


/-! Nonsingularity of the intercept and the first `s - 1` coarse contrasts
from each factor, for an arbitrary positive alphabet size. -/

namespace ChenSOA

open Matrix

/-- The coarse Gram matrix has intercept entry `N` and, for each factor,
a block `N (s I - J)` of size `s - 1`, where `J` is the all-ones matrix. -/
def coarseGramEntry (N s : ℕ) {m : ℕ} :
    Option (Fin m × Fin (s - 1)) → Option (Fin m × Fin (s - 1)) → ℤ
  | none, none => N
  | some _, none | none, some _ => 0
  | some (i, a), some (j, b) =>
      if i = j then (if a = b then (s : ℤ) - 1 else -1) * (N : ℤ) else 0

private theorem coarse_block_apply {N s m : ℕ}
    (x : Option (Fin m × Fin (s - 1)) → ℤ) (i : Fin m) (a : Fin (s - 1)) :
    (∑ k, coarseGramEntry N s (some (i, a)) k * x k) =
      (N : ℤ) * (s * x (some (i, a)) - ∑ b, x (some (i, b))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [coarseGramEntry, zero_mul, zero_add]
  have hblock (j : Fin m) :
      (∑ b : Fin (s - 1), (if i = j then (if a = b then (s : ℤ) - 1 else -1) * N else 0) *
        x (some (j, b))) =
      if i = j then ∑ b : Fin (s - 1), (if a = b then (s : ℤ) - 1 else -1) * N *
        x (some (j, b)) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hblock]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = ∑ b : Fin (s - 1), (N : ℤ) *
        ((if a = b then s * x (some (i, b)) else 0) - x (some (i, b))) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hab : a = b <;> simp [hab]
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp

/-- The integral Gram determinant of the coarse contrasts is nonzero.
The entry hypothesis can be discharged directly by counting coarse cells. -/
theorem coarse_gram_det_ne_zero {N s m : ℕ} (hN : 0 < N) (hs : 0 < s)
    (A : Matrix (Option (Fin m × Fin (s - 1))) (Fin N) ℤ)
    (hA : ∀ i j, (A * Aᵀ) i j = coarseGramEntry N s i j) :
    (A * Aᵀ).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  have hrow (i) : (∑ j, coarseGramEntry N s i j * x j) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, hA, Pi.zero_apply] using congrFun hzero i
  have hblock (i : Fin m) (a : Fin (s - 1)) :
      (s : ℤ) * x (some (i, a)) = ∑ b, x (some (i, b)) := by
    have h := hrow (some (i, a))
    rw [coarse_block_apply] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hN')
  apply hx
  funext k
  cases k with
  | none =>
    have h := hrow none
    simpa [Fintype.sum_option, coarseGramEntry, hN.ne'] using h
  | some k =>
    obtain ⟨i, a⟩ := k
    have hconst (b : Fin (s - 1)) : x (some (i, b)) = x (some (i, a)) :=
      mul_left_cancel₀ hs' ((hblock i b).trans (hblock i a).symm)
    have h := hblock i a
    conv_rhs at h => arg 2; ext b; rw [hconst b]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at h
    change x (some (i, a)) = 0
    linarith

end ChenSOA



/-! The integral Gram rank obstruction for an arbitrary alphabet size. -/

namespace ChenSOA

open Matrix

/-- A nonzero scalar times I-J is invertible modulo a prime dividing the dimension. -/
private theorem general_fine_det {m p : ℕ} [Fact p.Prime] (hmp : p ∣ m)
    (b : ZMod p) (hb : b ≠ 0) (G : Matrix (Fin m) (Fin m) ℤ)
    (hG : G.map (Int.castRingHom (ZMod p)) = b • (1 - of (fun _ _ => 1))) :
    G.det ≠ 0 := by
  let J : Matrix (Fin m) (Fin m) (ZMod p) := of (fun _ _ => 1)
  have hJJ : J * J = 0 := by
    ext i j
    simp [J, Matrix.mul_apply, (ZMod.natCast_eq_zero_iff m p).mpr hmp]
  have hinv : (1-J)*(1+J) = 1 := by
    calc
      (1-J)*(1+J) = 1-J*J := by noncomm_ring
      _ = 1 := by rw [hJJ, sub_zero]
  have hD := Matrix.det_ne_zero_of_right_inverse hinv
  intro h
  have e := (Int.castRingHom (ZMod p)).map_det G
  change (Int.castRingHom (ZMod p)) G.det = (G.map (Int.castRingHom (ZMod p))).det at e
  rw [h, map_zero, hG, Matrix.det_smul] at e
  exact (mul_ne_zero (pow_ne_zero _ hb) hD) e.symm

/-- Orthogonal blocks with nonzero Gram determinants require the sum of their
row counts in the ambient space. -/
private theorem general_rank_bound {t : Type*} [Fintype t] [DecidableEq t] {n m : ℕ}
    (A : Matrix t (Fin n) ℤ) (V : Matrix (Fin m) (Fin n) ℤ)
    (G : Matrix (Fin m) (Fin m) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hA : (A*Aᵀ).det ≠ 0) (hAV : A*Vᵀ = 0) (hV : V*Vᵀ = d • G) (hG : G.det ≠ 0) :
    Fintype.card t + m ≤ n := by
  let B := Matrix.fromRows A V
  have hdet : (B*Bᵀ).det ≠ 0 := by
    dsimp only [B]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAV, hV,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul]
    exact mul_ne_zero hA (mul_ne_zero (pow_ne_zero _ hd) hG)
  have h := (Matrix.rank_mul_le_left B Bᵀ).trans B.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hdet] at h
  simpa using h

/-- Raw Gram-entry version. No prime-power or square-free condition on s is required. -/
theorem general_gram_impossible {t : Type*} [Fintype t] [DecidableEq t] {s l m n : ℕ}
    (hs : 2 ≤ s) (hl : 0 < l) (hnd : ¬ s ∣ l)
    (hm : m = s^2*l) (hn : n = s^3*l) (ht : Fintype.card t = 1+(s-1)*m)
    (A : Matrix t (Fin n) ℤ) (V : Matrix (Fin m) (Fin n) ℤ)
    (hA : (A*Aᵀ).det ≠ 0) (hAV : A*Vᵀ = 0)
    (hdiag : ∀ i, (V*Vᵀ) i i = (s:ℤ)^2*((s:ℤ)-1)*(l:ℤ))
    (hoff : ∀ i j, i ≠ j → ∃ z : ℤ, (V*Vᵀ) i j = (s:ℤ)^2*z-(s:ℤ)*(l:ℤ)) :
    False := by
  classical
  let g := s.gcd l
  let a := s/g
  let b := l/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right s hl
  have hsag : a*g = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s l)
  have hlbg : b*g = l := Nat.div_mul_cancel (Nat.gcd_dvd_right s l)
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have ha1 : a ≠ 1 := by
    intro ha
    have hgs : g = s := by simpa [ha] using hsag
    exact hnd (hgs ▸ Nat.gcd_dvd_right s l)
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime ha1
  let _ : Fact p.Prime := ⟨hp⟩
  have hpa : p ∣ a := Nat.minFac_dvd a
  have hpb : ¬ p ∣ b := by
    intro h
    have h' := Nat.dvd_gcd hpa h
    rw [hcop.gcd_eq_one] at h'
    exact hp.not_dvd_one h'
  have hps : p ∣ s := hpa.trans ⟨g, hsag.symm⟩
  have hpm : p ∣ m := by
    rw [hm, pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hps s) l
  have hza : (a : ℤ)*(g : ℤ) = (s : ℤ) := by exact_mod_cast hsag
  have hzb : (b : ℤ)*(g : ℤ) = (l : ℤ) := by exact_mod_cast hlbg
  let Z : Matrix (Fin m) (Fin m) ℤ := of fun i j =>
    if e : i = j then ((s : ℤ)-1)*(l : ℤ) else (hoff i j e).choose
  let G : Matrix (Fin m) (Fin m) ℤ := of fun i j =>
    (a : ℤ)*Z i j + (if i = j then 0 else -(b : ℤ))
  have hV : V*Vᵀ = ((s : ℤ)*(g : ℤ)) • G := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [G, Z, Matrix.smul_apply, hdiag]
      linear_combination -((s : ℤ)*((s : ℤ)-1)*(l : ℤ))*hza
    · rw [(hoff i j e).choose_spec]
      simp [G, Z, e, Matrix.smul_apply]
      linear_combination -((s : ℤ)*(hoff i j e).choose)*hza + (s : ℤ)*hzb
  have hG : G.map (Int.castRingHom (ZMod p)) =
      (b : ZMod p) • (1 - of (fun _ _ => 1)) := by
    have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
    ext i j
    by_cases e : i = j <;> simp [G, e, h0]
  have hd := general_fine_det hpm (b : ZMod p)
    (fun e => hpb ((ZMod.natCast_eq_zero_iff b p).mp e)) G hG
  have hd' : (s : ℤ)*(g : ℤ) ≠ 0 := by positivity
  have hbound := general_rank_bound A V G _ hd' hA hAV hV hd
  have hsm : (s-1)*m + m = s*m := by
    rw [← Nat.succ_mul, show (s-1).succ = s by omega]
  have hnm : n = s*m := by rw [hn, hm]; ring
  omega



end ChenSOA



namespace ChenSOA.General

open Finset Matrix

abbrev Design (s n m : ℕ) := Fin m → Fin n → Fin s × Fin s
abbrev Cell (s : ℕ) := Fin s × Fin s × Fin s

def cell {s n m : ℕ} (D : Design s n m) (i j : Fin m) (r : Fin n) : Cell s :=
  ((D i r).1, (D i r).2, (D j r).1)

/-- Strength two plus for an array with s squared levels, coded as two base-s digits. -/
def StrengthTwoPlus {s n m : ℕ} (index : ℕ) (D : Design s n m) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ x : Cell s, (univ.filter fun r => cell D i j r = x).card = index

private theorem moment {s n m u : ℕ} {D : Design s n m} (H : StrengthTwoPlus u D)
    (i j : Fin m) (hne : i ≠ j) (f g h : Fin s → ℤ) :
    ∑ r, f (D i r).1 * g (D i r).2 * h (D j r).1 =
      (u : ℤ) * ((∑ a, f a) * (∑ b, g b) * (∑ c, h c)) := by
  let w : Cell s → ℤ := fun x => f x.1 * g x.2.1 * h x.2.2
  change ∑ r, w (cell D i j r) = _
  calc
    _ = (u : ℤ) * ∑ x, w x := by
      rw [← sum_fiberwise' univ (cell D i j) w, mul_sum]
      exact sum_congr rfl fun x _ => by simp [H i j hne x]
    _ = _ := by simp [w, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, mul_assoc]

def pick {s : ℕ} (a x : Fin s) : ℤ := if x=a then 1 else 0
def score {s : ℕ} (a x : Fin s) : ℤ := (s : ℤ) * pick a x - 1

@[simp] private lemma pick_sum {s : ℕ} (a : Fin s) : ∑ x, pick a x = 1 := by simp [pick]
@[simp] private lemma score_sum {s : ℕ} (a : Fin s) : ∑ x, score a x = 0 := by
  simp [score, sum_sub_distrib, ← mul_sum]

private lemma picks {s : ℕ} (a b x : Fin s) : pick a x * pick b x =
    if a=b then pick a x else 0 := by
  by_cases h : a=b <;> by_cases h' : x=a <;> simp [pick, *]

private lemma score_pair_sum {s : ℕ} (a b : Fin s) :
    ∑ x, score a x * score b x = if a=b then (s : ℤ)*((s : ℤ)-1) else -(s : ℤ) := by
  have term (x : Fin s) : score a x * score b x =
      (s:ℤ)^2 * (pick a x * pick b x) - s*pick a x - s*pick b x + 1 := by unfold score; ring
  simp_rw [term, picks]
  by_cases h : a=b <;> simp [h, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

def coarseMatrix {s n m : ℕ} (D : Design s n m) : Matrix (Option (Fin m × Fin (s-1))) (Fin n) ℤ
  | none, _ => 1
  | some (i,a), r => score (a.castLT (by have := a.isLt; omega)) (D i r).1

def fineMatrix {s n m : ℕ} [NeZero s] (D : Design s n m) : Matrix (Fin m) (Fin n) ℤ :=
  fun i r => pick 0 (D i r).1 * score 0 (D i r).2

private theorem one_coarse {s n m u : ℕ} [Nontrivial (Fin m)] {D : Design s n m}
    (H : StrengthTwoPlus u D) (i : Fin m) (f : Fin s → ℤ) :
    ∑ r, f (D i r).1 = (u:ℤ)*s^2*(∑ a, f a) := by
  obtain ⟨j,hj⟩ := exists_ne i
  have h := moment H i j hj.symm f (fun _ => 1) (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]
  ring

private lemma zeros {s n m u : ℕ} [Nontrivial (Fin m)] {D : Design s n m}
    (H : StrengthTwoPlus u D) (i : Fin m) (a : Fin s) : ∑ r, score a (D i r).1 = 0 := by
  simp [one_coarse H i]

theorem coarse_gram_entries {s m u : ℕ} [Nontrivial (Fin m)] {D : Design s (s^3*u) m}
    (H : StrengthTwoPlus u D) : ∀ i j,
    (coarseMatrix D * (coarseMatrix D)ᵀ) i j = match i,j with
      | none, none => ((s^3*u : ℕ) : ℤ)
      | some (i,a), some (j,b) => if i=j then
          (if a=b then (s:ℤ)-1 else -1) * (s^3*u : ℕ) else 0
      | _,_ => 0 := by
  intro i j
  cases i with
  | none => cases j with
    | none => simp [Matrix.mul_apply, coarseMatrix]
    | some j => obtain ⟨j,b⟩ := j; simpa [Matrix.mul_apply, coarseMatrix] using zeros H j _
  | some i =>
    obtain ⟨i,a⟩ := i
    cases j with
    | none => simpa [Matrix.mul_apply, coarseMatrix] using zeros H i _
    | some j =>
      obtain ⟨j,b⟩ := j
      let a' : Fin s := a.castLT (by have := a.isLt; omega)
      let b' : Fin s := b.castLT (by have := b.isLt; omega)
      by_cases hij : i=j
      · subst j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, coarseMatrix, ↓reduceIte]
        have e := one_coarse H i (fun x => score a' x * score b' x)
        rw [e, score_pair_sum]
        have hab : a'=b' ↔ a=b := by simp [a',b',Fin.ext_iff]
        by_cases h : a=b <;> simp [hab,h] <;> ring
      · have h := moment H i j hij (score a') (fun _ => 1) (score b')
        simpa [Matrix.mul_apply, coarseMatrix, hij, a',b'] using h

theorem coarse_fine_gram {s n m u : ℕ} [NeZero s] [Nontrivial (Fin m)] {D : Design s n m}
    (H : StrengthTwoPlus u D) : coarseMatrix D * (fineMatrix D)ᵀ = 0 := by
  ext i j
  obtain ⟨k,hk⟩ := exists_ne j
  cases i with
  | none =>
    simpa [Matrix.mul_apply, coarseMatrix, fineMatrix] using
      moment H j k hk.symm (pick 0) (score 0) (fun _ => 1)
  | some i =>
    obtain ⟨i,a⟩ := i
    let a' : Fin s := a.castLT (by have := a.isLt; omega)
    by_cases h : i=j
    · subst i
      simpa [Matrix.mul_apply, coarseMatrix, fineMatrix, a', mul_assoc] using
        moment H j k hk.symm (fun x => score a' x * pick 0 x) (score 0) (fun _ => 1)
    · simpa [Matrix.mul_apply, coarseMatrix, fineMatrix, a', mul_left_comm, mul_comm, mul_assoc]
        using moment H j i (Ne.symm h) (pick 0) (score 0) (score a')

theorem fine_diagonal {s n m u : ℕ} [NeZero s] [Nontrivial (Fin m)] {D : Design s n m}
    (H : StrengthTwoPlus u D) (i : Fin m) :
    (fineMatrix D * (fineMatrix D)ᵀ) i i = (s:ℤ)^2*(s-1)*u := by
  obtain ⟨j,hj⟩ := exists_ne i
  have h := moment H i j hj.symm (fun x => pick 0 x * pick 0 x)
    (fun y => score 0 y * score 0 y) (fun _ => 1)
  simp [picks,score_pair_sum] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fineMatrix]
  convert h using 1
  · apply sum_congr rfl
    intro r _
    by_cases hzero : (D i r).1 = 0 <;> simp [pick, hzero]
  · ring

theorem fine_off_diagonal {s n m u : ℕ} [NeZero s] {D : Design s n m}
    (H : StrengthTwoPlus u D) (i j : Fin m) (hne : i ≠ j) : ∃ h : ℤ,
    (fineMatrix D * (fineMatrix D)ᵀ) i j = (s:ℤ)^2*h-s*u := by
  let c (i : Fin m) (r : Fin n) := pick 0 (D i r).1
  let f (i : Fin m) (r : Fin n) := pick 0 (D i r).2
  let z (i : Fin m) (r : Fin n) := c i r * f i r
  have p := moment H i j hne (pick 0) (pick 0) (pick 0)
  have q := moment H j i (Ne.symm hne) (pick 0) (pick 0) (pick 0)
  have t := moment H i j hne (pick 0) (fun _ => 1) (pick 0)
  simp only [pick_sum, mul_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at p q t
  change ∑ r, z i r * c j r = _ at p
  change ∑ r, z j r * c i r = _ at q
  change ∑ r, c i r * c j r = _ at t
  use ∑ r, z i r * z j r
  have term (r : Fin n) : fineMatrix D i r * fineMatrix D j r =
      (s:ℤ)^2*(z i r*z j r)-s*(z i r*c j r)-s*(z j r*c i r)+c i r*c j r := by
    dsimp [fineMatrix, score,z,c,f]; ring
  simp only [Matrix.mul_apply, Matrix.transpose_apply, term, sum_add_distrib, sum_sub_distrib,
    ← mul_sum]
  rw [p,q,t]
  ring

end ChenSOA.General

namespace ChenSOA.General

/-- The mixed-cell definition implies the strict index bound at every alphabet size
that does not divide the index. -/
theorem factor_bound {s u m : ℕ} (hs : 2 ≤ s) (hu : 0 < u) (hnd : ¬ s ∣ u)
    (D : Design s (s^3*u) m) (H : StrengthTwoPlus u D) : m < s^2*u := by
  classical
  by_contra! hm
  let k := s^2*u
  let e : Fin k ↪ Fin m := Fin.castLEEmb hm
  let R : Design s (s^3*u) k := fun i => D (e i)
  have HR : StrengthTwoPlus u R := by
    intro i j hij x
    exact H (e i) (e j) (e.injective.ne hij) x
  have hk : 2 ≤ k := by
    dsimp [k]
    have := Nat.le_mul_of_pos_right (s^2) hu
    have := Nat.le_self_pow two_ne_zero s
    omega
  let _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  let _ : NeZero s := ⟨by omega⟩
  have hN : 0 < s^3*u := by positivity
  apply general_gram_impossible hs hu hnd (m := k) rfl rfl
    (t := Option (Fin k × Fin (s-1))) _ (coarseMatrix R) (fineMatrix R)
  · apply coarse_gram_det_ne_zero hN (by omega)
    intro i j
    have hh := coarse_gram_entries HR i j
    cases i with
    | none => cases j with
      | none => exact hh
      | some v => obtain ⟨a,b⟩ := v; exact hh
    | some v =>
      obtain ⟨a,b⟩ := v
      cases j with
      | none => exact hh
      | some w => obtain ⟨c,d⟩ := w; exact hh
  · exact coarse_fine_gram HR
  · exact fine_diagonal HR
  · exact fine_off_diagonal HR
  · simp [Nat.mul_comm, Nat.add_comm]

/-- Chen's four-level conjecture in the run-count form of the dissertation. -/
theorem chen_four_level_conjecture {n m : ℕ} (hn : n % 16 = 8)
    (D : Design 2 n m) (H : StrengthTwoPlus (n / 8) D) : m < n / 2 := by
  have h8 : 8 ∣ n := by omega
  obtain ⟨u, rfl⟩ := h8
  have hu : 0 < u := by omega
  have hodd : ¬ 2 ∣ u := by omega
  have H' : StrengthTwoPlus u D := by simpa using H
  have hm := factor_bound (s := 2) (by decide) hu hodd D H'
  norm_num at hm
  omega

#print axioms coarse_gram_entries
#print axioms coarse_fine_gram
#print axioms fine_diagonal
#print axioms fine_off_diagonal
#print axioms ChenSOA.coarse_gram_det_ne_zero
#print axioms ChenSOA.general_gram_impossible
#print axioms factor_bound
#print axioms chen_four_level_conjecture

end ChenSOA.General
