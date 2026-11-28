import Mathlib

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

namespace PerfectBinary

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

abbrev Q := ZMod 12786
abbrev K := ZMod 71
abbrev AlgebraQ := AddMonoidAlgebra K Q

private instance : Fact (Nat.Prime 71) := ⟨by decide⟩

private noncomputable def poly (f : Q → Q) (w : Q → K) : AlgebraQ :=
  ∑ x, AddMonoidAlgebra.single (f x) (w x)

private theorem sum_single (h : Q) (w : Q → K) :
    ∑ x, AddMonoidAlgebra.single h (w x) = AddMonoidAlgebra.single h (∑ x, w x) := by
  exact (map_sum (AddMonoidAlgebra.singleAddHom h) w Finset.univ).symm

private theorem reversed_product (w : Q → K) (zero : ∀ h, ∑ x, w x*w (x+h)=0) :
    poly (fun x => -x) w * poly id w=0 := by
  calc
    _ = ∑ x : Q, ∑ y : Q, AddMonoidAlgebra.single (-x+y) (w x*w y) := by
      simp only [poly,Finset.sum_mul,Finset.mul_sum,AddMonoidAlgebra.single_mul_single,id_eq]
      rw [Finset.sum_comm]
    _ = ∑ x : Q, ∑ h : Q, AddMonoidAlgebra.single h (w x*w (x+h)) := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      apply Fintype.sum_equiv (Equiv.addLeft x)
      intro h
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [sum_single,zero]
      simp

private theorem frobenius_neg (f : Q → Q) (w : Q → K) :
    (poly f w)^(71^355) = poly (fun x => -(f x)) w := by
  have p : ((71^355:ℕ):Q) = -1 := by decide
  have : CharP AlgebraQ 71 := charP_of_injective_algebraMap (algebraMap K AlgebraQ).injective 71
  unfold poly
  rw [sum_pow_char_pow 71 355]
  apply Finset.sum_congr rfl
  intro x _
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,p,neg_one_mul]
  have c := FiniteField.pow_card_pow 355 (w x)
  simpa only [ZMod.card] using congrArg (AddMonoidAlgebra.single (-(f x))) c

private theorem nil_of_return {R : Type*} [MonoidWithZero R] (B : R) (N : ℕ)
    (hN : 2≤N) (twice : B^(N*N)=B) (nil : B^(N+1)=0) : B=0 := by
  have ge : N+1≤N*N := by have := Nat.mul_le_mul_right N hN; omega
  rw [show N*N=(N+1)+(N*N-(N+1)) by omega,pow_add,nil,zero_mul] at twice
  exact twice.symm

theorem vanished (w : Q → K) (zero : ∀ h, ∑ x, w x*w (x+h)=0) : ∀ x, w x=0 := by
  let B := poly id w
  let N := 71^355
  have hN : 2≤N := by decide
  have once : B^N=poly (fun x => -x) w := frobenius_neg id w
  have twice : B^(N*N)=B := by
    rw [pow_mul,once,frobenius_neg]
    simp only [neg_neg]
    rfl
  have nil : B^(N+1)=0 := by rw [pow_succ,once]; exact reversed_product w zero
  have bzero : poly id w=0 := nil_of_return B N hN twice nil
  intro x
  have hit := congrArg (fun t : AlgebraQ => t.coeff x) bzero
  simpa [poly,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] using hit

/-- The quotient correlation, its total mass, and its diagonal second moment
    cannot all be realized by an integer vector. -/
theorem forbidden_moments (b : Q → ℤ) (mass : ∑ x, b x=16942801)
    (diag : ∑ x, b x*b x=22459474801)
    (mod_corr : ∀ h, ∑ x, (b x : K)*(b (x+h):K)=0) : False := by
  have reductions := vanished (fun x => (b x:K)) mod_corr
  have div (x : Q) : (71:ℤ) ∣ b x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (reductions x)
  choose y hy using div
  simp_rw [hy] at mass diag
  rw [←Finset.mul_sum] at mass
  have fact (x : Q) : 71*y x*(71*y x)=5041*(y x*y x) := by ring
  simp_rw [fact] at diag
  rw [←Finset.mul_sum] at diag
  have nonnegative (x : Q) : 0 ≤ y x*y x-37*y x+342 := by
    have prod : 0 ≤ (y x-18)*(y x-19) := by
      by_cases le : y x≤18
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith only [prod]
  have h := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => nonnegative x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  omega

#print axioms vanished
#print axioms forbidden_moments
end PerfectBinary

namespace PerfectBinary

abbrev G := ZMod 33895686

/-- Count oriented pairs in D separated by cyclic shift h. -/
def differenceCount (D : Finset G) (h : G) : ℤ :=
  ∑ x : G, if x∈D ∧ x+h∈D then (1:ℤ) else 0

def indicator (D : Finset G) (x : G) : ℤ := if x∈D then 1 else 0

theorem indicator_corr (D : Finset G) (h : G) :
    corr (indicator D) h=differenceCount D h := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases a : x∈D <;> by_cases b : x+h∈D <;> simp [indicator,a,b]

theorem indicator_mass (D : Finset G) : ∑ x, indicator D x = (D.card:ℤ) := by
  simp [indicator]

theorem no_difference_set (D : Finset G) (size : D.card=16942801)
    (diff : ∀ h : G, h≠0 → differenceCount D h=8468880) : False := by
  classical
  have divides : 12786 ∣ 33895686 := ⟨2651,by decide⟩
  let f : G →+ Q := (ZMod.castHom divides Q).toAddMonoidHom
  have onto : Function.Surjective f := ZMod.castHom_surjective divides
  let b := mass f (indicator D)
  have equal := fiber_eq f onto
  have sum_fib : (∑ r:Q, ∑ x:G, if f x=r then (1:ℤ) else 0)=33895686 := by
    rw [Finset.sum_comm]
    simp [ZMod.card]
  simp_rw [equal] at sum_fib
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at sum_fib
  have fibers (r : Q) : (∑ x:G, if f x=r then (1:ℤ) else 0)=2651 := by
    rw [equal]
    omega
  have ind := indicator_mass D
  rw [size] at ind
  have tot : ∑ r, b r=16942801 := by
    dsimp [b,mass]
    rw [Finset.sum_comm]
    simpa using ind
  have counts (h : G) : corr (indicator D) h=8468880+(if h=0 then 8473921 else 0) := by
    by_cases z : h=0
    · subst h
      rw [indicator_corr]
      simpa [differenceCount,indicator] using ind
    · simp [indicator_corr,diff h z,z]
  have proj (r : Q) : corr b r=2651*8468880+(if r=0 then 8473921 else 0) :=
    projected_difference f (indicator D) 2651 8468880 8473921 fibers counts r
  apply forbidden_moments b tot
  · simpa [corr] using proj 0
  · intro h
    have e := congrArg (fun z : ℤ => (z:K)) (proj h)
    dsimp [corr] at e
    push_cast at e
    have left : (22451000880:K)=0 := by decide
    have right : (8473921:K)=0 := by decide
    by_cases hz : h=0 <;> simpa [hz,left,right] using e

#print axioms no_difference_set
end PerfectBinary

namespace PerfectBinary

private theorem sum_corr (s : G → ℤ) : (∑ x, s x)*(∑ x, s x)=∑ h, corr s h := by
  have shift (i : G) : (∑ t, s (i+t))=∑ t, s t :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  unfold corr
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,shift]

private theorem positive_impossible (s : G → ℤ) (signs : ∀ x, s x=1 ∨ s x= -1)
    (total : ∑ x,s x=10084) (off : ∀ h : G, h≠0 → corr s h=2) : False := by
  classical
  let D := Finset.univ.filter fun x : G => s x= -1
  let b := indicator D
  have repr (x:G) : s x=1-2*b x := by
    rcases signs x with e | e <;> simp [b,indicator,D,e]
  have sum := total
  simp_rw [repr] at sum
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,←Finset.mul_sum] at sum
  have mass : (∑ x,b x)=16942801 := by omega
  apply no_difference_set D
  · have := indicator_mass D
    change (∑ x,b x)=_ at this
    omega
  · intro h hh
    have shift : (∑ x,b (x+h))=∑ x,b x :=
      Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ => rfl
    have c := off h hh
    have eq : corr s h=33895686-4*(∑ x,b x)+4*corr b h := by
      calc
        _ = ∑ x:G, (1-2*b x-2*b (x+h)+4*(b x*b (x+h))) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [repr x,repr (x+h)]
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
            Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,shift,corr]
          ring
    rw [←indicator_corr]
    change corr b h = _
    omega

/-- The original signed sequence question. No sign sequence of period
    33,895,686 has periodic autocorrelation +2 at every nonzero shift. -/
theorem no_perfect_binary_sequence (s : ZMod 33895686 → ℤ)
    (signs : ∀ x, s x=1 ∨ s x= -1)
    (off : ∀ h : ZMod 33895686, h≠0 → ∑ x, s x*s (x+h)=2) : False := by
  let S := ∑ x, s x
  have diag : corr s 0=33895686 := by
    have each (x:G) : s x*s x=1 := by
      rcases signs x with e | e <;> simp [e]
    simp [corr,each,ZMod.card]
  have all (h : G) : corr s h=2+(if h=0 then 33895684 else 0) := by
    by_cases z : h=0
    · simp [z,diag]
    · simpa [z,corr] using off h z
  have sq := sum_corr s
  change S*S=_ at sq
  simp_rw [all] at sq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at sq
  norm_num at sq
  have fact : (S-10084)*(S+10084)=0 := by nlinarith only [sq]
  rcases mul_eq_zero.mp fact with pos | neg
  · exact positive_impossible s signs (by change S=10084; omega) off
  · apply positive_impossible (fun x => -s x)
    · intro x
      rcases signs x with e | e <;> simp [e]
    · rw [Finset.sum_neg_distrib]
      change -S=10084
      omega
    · intro h hh
      simpa [corr] using off h hh

#print axioms no_perfect_binary_sequence
end PerfectBinary
