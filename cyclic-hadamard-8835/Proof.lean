import Mathlib

namespace HadamardProjection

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


end HadamardProjection

namespace Hadamard8835

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

/-- At the origin use the sign with total sum one, namely one minus twice
    the indicator of the putative difference set. -/
private theorem finite_profile :
    ∀ i : Fin 24, ∀ j : Fin 91,
      let u : ℤ := 8*((i:ℤ)-12)+3
      let d : ℤ := 2*((j:ℤ)-45)
      16*d^2 + 15*u^2 + 374*u = 35369 → u = -5 := by decide

private theorem abs_bound (x b : ℤ) (hb : 0 ≤ b)
    (hx : x^2 < (b+1)^2) : -b ≤ x ∧ x ≤ b := by
  constructor
  · by_contra! h
    have h' : x ≤ -(b+1) := by omega
    nlinarith [mul_nonneg (show 0 ≤ -x-(b+1) by omega) (show 0 ≤ -x+(b+1) by omega)]
  · by_contra! h
    have h' : b+1 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x-(b+1) by omega) (show 0 ≤ x+(b+1) by omega)]

/-- The projections onto C3 and C5 determine the signed central sums. -/
theorem axes (a b c d : ℤ) (h₃ : a+2*b=1) (h₅ : c+4*d=1)
    (n₃ : (a-b)^2=8836) (n₅ : (c-d)^2=8836) : a=63 ∧ c= -75 := by
  have f₃ : (a-b-94)*(a-b+94)=0 := by nlinarith
  have f₅ : (c-d-94)*(c-d+94)=0 := by nlinarith
  rcases mul_eq_zero.mp f₃ with h|h <;> rcases mul_eq_zero.mp f₅ with g|g <;> omega

/-- If the C15 orbit entries have the stated integral correlations then
    its origin sum is -5. The C3 and C5 origin sums are the two linear inputs. -/
theorem origin_sum (u x y z t : ℤ) (sum₃ : u+4*y=63) (sum₅ : u+2*z= -75)
    (mass : u+4*x+4*y+2*z+4*t=1)
    (energy : u^2+4*x^2+4*y^2+2*z^2+4*t^2=8247)
    (hy : Odd y) (hx : Odd x) (ht : Odd t) : u= -5 := by
  have ub := abs_bound u 90 (by decide) (by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg t])
  have xb := abs_bound x 45 (by decide) (by nlinarith [sq_nonneg u,sq_nonneg y,sq_nonneg z,sq_nonneg t])
  have tb := abs_bound t 45 (by decide) (by nlinarith [sq_nonneg u,sq_nonneg x,sq_nonneg y,sq_nonneg z])
  have r : 16*(x-t)^2+15*u^2+374*u=35369 := by
    have sy : 4*y=63-u := by omega
    have sz : 2*z= -75-u := by omega
    have sx : 4*(x+t)=13+u := by omega
    linear_combination 8*energy - 2*(congrArg (fun w : ℤ => w^2) sy) -
      4*(congrArg (fun w : ℤ => w^2) sz) - (congrArg (fun w : ℤ => w^2) sx)
  obtain ⟨oy,hy⟩ := hy
  obtain ⟨ox,hx⟩ := hx
  obtain ⟨ot,ht⟩ := ht
  let i : Fin 24 := ⟨(19-oy).toNat,by omega⟩
  let j : Fin 91 := ⟨(ox-ot+45).toNat,by omega⟩
  have ui : 8*((i:ℤ)-12)+3=u := by dsimp [i]; omega
  have dj : 2*((j:ℤ)-45)=x-t := by dsimp [j]; omega
  have cert := finite_profile i j
  dsimp only at cert
  rw [ui,dj] at cert
  exact cert r

/-- The orbits of sizes divisible by five vanish in this residue test.
    The remaining 19 points have orbit sizes 1,9,9. -/
theorem fiber_mod_five (a b c : ℤ) (ha : a=1 ∨ a= -1)
    (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) : ¬ (5:ℤ) ∣ a+9*b+9*c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide

#print axioms axes
#print axioms origin_sum
#print axioms fiber_mod_five

end Hadamard8835

namespace HadamardMultiplier

/-- A square-zero lifting step for Frobenius on a cyclic group ring modulo p².
    The hypotheses are the three congruences in its reduction modulo p. -/
theorem frobenius_square_lift {R : Type*} [CommRing R]
    (a b p ua ub A C B : R) (r q : ℕ) (hr : 1 ≤ r) (hq : r+1 ≤ q)
    (hp : p*p=0) (hab : a*b=0) (huab : ua*ub=0)
    (ha : ua=a^r+p*A) (hb : b^r=ub+p*C) (hqB : b^q=b+p*B) :
    ua*b=0 := by
  have cancel : a^r*b=0 := by
    rw [show r=(r-1)+1 by omega, pow_succ]
    rw [mul_assoc, hab, mul_zero]
  have t : ua*b=p*A*b := by rw [ha,add_mul,cancel,zero_add]
  have pzero : p*(ua*b)=0 := by rw [t]; linear_combination (A*b)*hp
  have van : (ua*b)*b^r=0 := by
    rw [hb]
    linear_combination b*huab + C*pzero
  have ret : (ua*b)*b^(q-1)=ua*b := by
    calc
      _ = (p*A)*b^q := by rw [t, mul_assoc, ← pow_succ', show q-1+1=q by omega]
      _ = ua*b := by rw [hqB,t]; linear_combination (A*B)*hp
  rw [← ret, show q-1=r+(q-1-r) by omega, pow_add, ← mul_assoc, van, zero_mul]

/-- An integral vector of sum one and squared norm one is a positive point mass. -/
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

#print axioms frobenius_square_lift
#print axioms single_point

abbrev G := ZMod 8835
private abbrev K := ZMod 47
private abbrev L := ZMod 2209
abbrev GroupRing (T : Type*) [Semiring T] := AddMonoidAlgebra T G
noncomputable def push (T : Type*) [Semiring T] : GroupRing T →+* GroupRing T :=
  AddMonoidAlgebra.mapDomainRingHom T (nsmulAddMonoidHom 47)
private def redScalar : L →+* K := ZMod.castHom (by decide : 47 ∣ 2209) K
private noncomputable def red : GroupRing L →+* GroupRing K :=
  AddMonoidAlgebra.mapRingHom G redScalar
private instance : Fact (Nat.Prime 47) := ⟨by decide⟩
set_option exponentiation.threshold 256
set_option maxRecDepth 10000

private theorem sum_single_coeff {T : Type*} [Semiring T] (u : GroupRing T) :
    ∑ i : G, AddMonoidAlgebra.single i (u.coeff i) = u := by
  classical
  ext i
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]

private theorem frobenius (a : GroupRing K) (f : ℕ) :
    a^(47^f) = ∑ i : G, AddMonoidAlgebra.single (((47^f:ℕ):G)*i) (a.coeff i) := by
  have : CharP (GroupRing K) 47 :=
    charP_of_injective_algebraMap (algebraMap K (GroupRing K)).injective 47
  conv_lhs => rw [← sum_single_coeff a]
  rw [sum_pow_char_pow 47 f]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  exact congrArg (AddMonoidAlgebra.single _) (by simpa only [ZMod.card] using FiniteField.pow_card_pow f (a.coeff i))

private theorem reduce_push (a : GroupRing L) : red (push L a)=(red a)^47 := by
  have comm := DFunLike.congr_fun
    (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom redScalar (nsmulAddMonoidHom (α:=G) 47)) a
  change red (push L a)=push K (red a) at comm
  rw [comm]
  have f := frobenius (red a) 1
  simp only [pow_one] at f
  rw [f]
  conv_lhs => arg 2; rw [← sum_single_coeff (red a)]
  simp [push,AddMonoidAlgebra.mapDomainRingHom_apply,nsmul_eq_mul]

private theorem multiple (a : GroupRing L) (h : red a=0) :
    ∃ A : GroupRing L, a=47*A := by
  have scalar : ∀ r : L, redScalar r=0 → r=47*((r.val/47 : ℕ) : L) := by decide
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun i => (((a.coeff i).val/47 : ℕ):L))),?_⟩
  ext i
  have h' := congrArg (fun u : GroupRing K => u.coeff i) h
  change redScalar (a.coeff i)=0 at h'
  change a.coeff i = (((47 : ℕ) : GroupRing L) * _).coeff i
  rw [AddMonoidAlgebra.coeff_natCast_mul]
  exact scalar _ h'

/-- The congruence needed for the prime-square multiplier, for arbitrary
    elements of the actual cyclic group ring of order 8835. -/
theorem lift_in_group_ring (a b : GroupRing (ZMod 2209)) (h : a*b=0) :
    push (ZMod 2209) a * b=0 := by
  let q := 47^180
  have ret : (red b)^q=red b := by
    rw [show q=47^180 by rfl, frobenius]
    have qmod : (((47^180:ℕ):G))=1 := by decide
    simp only [qmod,one_mul]
    exact sum_single_coeff _
  obtain ⟨A,hA⟩ := multiple (push L a-a^47) (by simp [reduce_push])
  obtain ⟨C,hC⟩ := multiple (b^47-push L b) (by simp [reduce_push])
  obtain ⟨B,hB⟩ := multiple (b^q-b) (by simp [ret])
  apply frobenius_square_lift a b 47 (push L a) (push L b) A C B 47 q
  · decide
  · decide
  · have hz : (47:L)*47=0 := by decide
    simpa only [map_mul,map_ofNat,map_zero] using congrArg (algebraMap L (GroupRing L)) hz
  · exact h
  · rw [← map_mul,h,map_zero]
  · linear_combination hA
  · linear_combination hC
  · linear_combination hB

#print axioms lift_in_group_ring

private noncomputable def poly {T : Type*} [Semiring T] (m : G → G) (w : G → T) :
    GroupRing T := ∑ x, AddMonoidAlgebra.single (m x) (w x)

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

private def times47 : G ≃ G where
  toFun x := 47*x
  invFun x := 188*x
  left_inv x := by
    change 188*(47*x)=x
    rw [←mul_assoc,show (188:G)*47=1 by decide,one_mul]
  right_inv x := by
    change 47*(188*x)=x
    rw [←mul_assoc,show (47:G)*188=1 by decide,one_mul]

private theorem centering (w : G → ℤ) (m : G ≃ G) (mass : ∑ x,w x=4417) (h : G) :
    ∑ x, (8835*w x-4417)*(8835*w (m x+h)-4417) =
    8835^2*(∑ x,w x*w (m x+h)) - 8835*4417^2 := by
  have shifted : (∑ x, w (m x+h))=4417 := by
    rw [←mass]
    exact Fintype.sum_equiv (m.trans (Equiv.addRight h)) _ _ (by intros; rfl)
  have sep (x : G) : (8835*w x-4417)*(8835*w (m x+h)-4417) =
      8835^2*(w x*w (m x+h))-8835*4417*w x-8835*4417*w (m x+h)+4417^2 := by ring
  simp_rw [sep]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,mass,shifted]
  simp [ZMod.card]

/-- Every mixed difference count is 2208 modulo the order of the difference set. -/
theorem mixed_congruence (w : G → ℤ) (mass : ∑ x, w x=4417)
    (corr : ∀ h : G, ∑ x, w x*w (x+h)=2208+(if h=0 then 2209 else 0))
    (h : G) : (2209 : ℤ) ∣ (∑ x, w x*w (47*x+h))-2208 := by
  let v (x : G) : L := ((8835*w x-4417:ℤ):L)
  have casted (m : G ≃ G) (t : G) :
      ∑ x, v x*v (m x+t) = ((8835:L)^2* ((∑ x,w x*w (m x+t):ℤ):L) - 8835*4417^2) := by
    have hc := congrArg (fun a : ℤ => (a:L)) (centering w m mass t)
    simpa only [Int.cast_sum,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,v] using hc
  have c₁ : (8835:L)= -1 := by decide
  have c₂ : (4417:L)= -1 := by decide
  have c₃ : (2208:L)= -1 := by decide
  have orig (t : G) : ∑ x, v x * v (x+t)=0 := by
    have cent := casted (Equiv.refl G) t
    simp only [Equiv.refl_apply,corr,c₁,c₂] at cent
    rw [cent]
    by_cases ht : t=0
    · simp only [ht, ↓reduceIte]; decide
    · simp only [ht, ↓reduceIte]; decide
  have zero : poly (fun x : G => -x) v * poly id v=0 := by
    change poly (fun x : G => -(id x)) v * poly id v=0
    rw [corr_product]
    simp [poly,orig]
  have lift := lift_in_group_ring _ _ zero
  have moved : push L (poly (fun x : G => -x) v)=poly (fun x : G => -(47*x)) v := by
    simp [poly,push,AddMonoidAlgebra.mapDomainRingHom_apply,nsmul_eq_mul]
  rw [moved,corr_product (fun x : G => 47*x)] at lift
  have component := congrArg (fun a : GroupRing L => a.coeff h) lift
  simp [poly,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at component
  have eq := casted times47 h
  change (∑ x, v x*v (47*x+h)) = (8835:L)^2*((∑ x,w x*w (47*x+h):ℤ):L)-8835*4417^2 at eq
  rw [component,c₁,c₂] at eq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_ofNat,c₃]
  linear_combination -eq

#print axioms mixed_congruence

/-- The classical multiplier for these parameters, stated for the original
    indicator on all 8835 positions. -/
theorem multiplier_shift (w : G → ℤ) (binary : ∀ x, w x=0 ∨ w x=1)
    (mass : ∑ x, w x=4417)
    (corr : ∀ h : G, ∑ x, w x*w (x+h)=2208+(if h=0 then 2209 else 0)) :
    ∃ g : G, ∀ x, w (47*x+g)=w x := by
  classical
  let c (h : G) := ∑ x, w x*w (47*x+h)
  have tr (t : G) : ∑ h, w (t+h)=4417 := by
    rw [← mass]; exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (by intros; rfl)
  have sumc : ∑ h, c h=4417^2 := by
    simp only [c]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, tr]
    rw [← Finset.sum_mul,mass]
    decide
  have pair (x y : G) : ∑ h, w (47*x+h)*w (47*y+h)=2208+(if x=y then 2209 else 0) := by
    have equ : (47*y-47*x:G)=0 ↔ x=y := by
      rw [sub_eq_zero]
      exact ⟨fun hh => (times47.injective hh).symm, fun hh => by rw [hh]⟩
    have hcorr := corr (47*y-47*x)
    simp only [equ] at hcorr
    rw [← hcorr]
    apply Fintype.sum_equiv (Equiv.addLeft (47*x))
    intro t
    simp only [Equiv.coe_addLeft]
    congr 2
    abel
  have energy : ∑ h, (c h)^2=2208*4417^2+2209*4417 := by
    have exp (h : G) : (c h)^2=∑ x,∑ y, w x*w y*(w (47*x+h)*w (47*y+h)) := by
      simp only [c,pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    simp_rw [exp]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x, ∑ y, w x*w y*(2208+(if x=y then 2209 else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        simp_rw [←Finset.mul_sum,pair]
      _ = ∑ x, (w x*4417*2208 + w x*w x*2209) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,mass,mul_ite]
      _ = _ := by
        have idem (x : G) : w x*w x=w x := by rcases binary x with h|h <;> simp [h]
        simp_rw [idem]
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,mass]
        ring
  choose z hz using (mixed_congruence w mass corr)
  have rep (h : G) : c h=2209*z h+2208 := by have h' := hz h; change c h-2208=_ at h'; omega
  have zmass : ∑ h, z h=1 := by
    simp_rw [rep] at sumc
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at sumc
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at sumc
    norm_num at sumc
    omega
  have zenergy : ∑ h, (z h)^2=1 := by
    have expand (h : G) : (c h)^2=2209^2*(z h)^2+(2*2209*2208)*z h+2208^2 := by rw [rep]; ring
    simp_rw [expand] at energy
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,zmass] at energy
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at energy
    norm_num at energy
    omega
  obtain ⟨g,hg,_⟩ := single_point z zmass zenergy
  have cg : c g=4417 := by rw [rep,hg]; decide
  refine ⟨g,?_⟩
  have moved : ∑ x, w (47*x+g)=4417 := by
    rw [←mass]
    exact Fintype.sum_equiv (times47.trans (Equiv.addRight g)) _ _ (by intros; rfl)
  have diff (x : G) : (w (47*x+g)-w x)^2 = w (47*x+g) + w x -2*(w x*w (47*x+g)) := by
    rcases binary x with f|f <;> rcases binary (47*x+g) with t|t <;> rw [f,t] <;> decide
  have zero : ∑ x, (w (47*x+g)-w x)^2=0 := by
    simp_rw [diff]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,moved,mass]
    change 4417+4417-2*c g=0
    rw [cg]; decide
  intro x
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w (47*j+g)-w j))).mp zero x (Finset.mem_univ x)
  nlinarith [sq_eq_zero_iff.mp h]

#print axioms multiplier_shift

/-- The input is an ordinary subset of the cyclic group with the specified
    cardinality and difference multiplicities. The output is a translate
    of its signed indicator, fixed by multiplication by 47. -/
theorem normalized_from_difference_set (D : Finset G) (size : D.card=4417)
    (counts : ∀ h : G, h≠0 →
      (∑ x : G, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=2208) :
    ∃ f : G → ℤ, (∀ x, f x=1 ∨ f x= -1) ∧
      (∑ x, f x=1) ∧ (∀ h : G, h≠0 → ∑ x, f x*f (x+h)= -1) ∧
      (∀ x, f (47*x)=f x) := by
  classical
  let w (x : G) : ℤ := if x∈D then 1 else 0
  have binary (x : G) : w x=0 ∨ w x=1 := by by_cases hx : x∈D <;> simp [w,hx]
  have mass : ∑ x,w x=4417 := by simp [w,size]
  have corr (h : G) : ∑ x,w x*w (x+h)=2208+(if h=0 then 2209 else 0) := by
    by_cases zero : h=0
    · subst h
      have idem (x : G) : w x*w x=w x := by rcases binary x with hx|hx <;> simp [hx]
      simp [idem,mass]
    · simp only [zero,↓reduceIte,add_zero]
      rw [←counts h zero]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈D <;> by_cases hh : x+h∈D <;> simp [w,hx,hh]
  obtain ⟨g,move⟩ := multiplier_shift w binary mass corr
  let s : G := -2881*g
  have hs : 46*s= -g := by
    dsimp [s]
    rw [←mul_assoc,show (46:G)*(-2881)= -1 by decide,neg_one_mul]
  have rel (x : G) : 47*(x+s)+g=47*x+s := by linear_combination hs
  have tr (t : G) : (∑ x, w (x+t)) =4417 := by
    rw [←mass]; exact Fintype.sum_equiv (Equiv.addRight t) _ _ (by intros; rfl)
  refine ⟨fun x => 1-2*w (x+s),?_,?_,?_,?_⟩
  · intro x; rcases binary (x+s) with hx|hx <;> simp [hx]
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,tr]
    simp [ZMod.card]
  · intro h hh
    have diff : (∑ x, w (x+s)*w (x+h+s))=2208 := by
      have hcorr := corr h
      simp only [hh,↓reduceIte,add_zero] at hcorr
      rw [←hcorr]
      apply Fintype.sum_equiv (Equiv.addRight s)
      intro x
      simp [add_right_comm]
    have point (x : G) : (1-2*w (x+s))*(1-2*w (x+h+s)) =
        1-2*w (x+s)-2*w (x+(h+s))+4*(w (x+s)*w (x+h+s)) := by rw [← add_assoc x h s]; ring
    simp_rw [point]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,tr,tr,diff]
    simp [ZMod.card]
  · intro x
    change 1-2*w (47*x+s)=1-2*w (x+s)
    rw [←rel,move]

#print axioms normalized_from_difference_set

/-- Conversely, an ideal sign sequence would supply exactly the smaller
    difference set used in the existence question. -/
theorem difference_set_from_ideal (f : G → ℤ) (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : G, h≠0 → ∑ x, f x*f (x+h)= -1) :
    ∃ D : Finset G, D.card=4417 ∧ ∀ h : G, h≠0 →
      (∑ x : G, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=2208 := by
  classical
  have full (h : G) : (∑ x,f x*f (x+h))= -1+(if h=0 then 8836 else 0) := by
    by_cases hh : h=0
    · have idem (x : G) : f x*f x=1 := by rcases signs x with hx|hx <;> rw [hx] <;> decide
      simp [hh,idem,ZMod.card]
    · simp [hh,corr]
  have translated (g : G → ℤ) (p : G) : (∑ x,g (x+p))=∑ x,g x :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ (by intros; rfl)
  have sums : (∑ x, f x)^2=1 := by
    calc
      _ = ∑ h, ∑ x, f x*f (x+h) := by
        rw [Finset.sum_comm]
        have each (x : G) : (∑ h, f (x+h))=∑ h,f h :=
          Fintype.sum_equiv (Equiv.addLeft x) _ _ (by intros; rfl)
        simp_rw [← Finset.mul_sum,each]
        rw [← Finset.sum_mul,pow_two]
      _ = _ := by simp_rw [full]; simp [Finset.sum_add_distrib,ZMod.card]
  have choice : (∑ x,f x)=1 ∨ (∑ x,f x)= -1 := by
    have prod : ((∑ x,f x)-1)*((∑ x,f x)+1)=0 := by nlinarith only [sums]
    rcases mul_eq_zero.mp prod with hh|hh <;> omega
  let a (x : G) := if (∑ y,f y)=1 then f x else -f x
  have amass : ∑ x,a x=1 := by rcases choice with hh|hh <;> simp [a,hh]
  have asign (x : G) : a x=1 ∨ a x= -1 := by
    rcases choice with hh|hh <;> rcases signs x with hx|hx <;> simp [a,hh,hx]
  have acorr (h : G) (hn : h≠0) : ∑ x,a x*a (x+h)= -1 := by
    rcases choice with hh|hh <;> simpa [a,hh] using corr h hn
  let D := Finset.univ.filter (fun x => a x= -1)
  let w (x : G) : ℤ := if x∈D then 1 else 0
  have rel (x : G) : a x=1-2*w x := by
    rcases asign x with hh|hh <;> simp [hh,w,D]
  have wm : ∑ x,w x=4417 := by
    simp_rw [rel] at amass
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at amass
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at amass
    omega
  have card : (D.card:ℤ)=4417 := by simpa [w] using wm
  refine ⟨D,by exact_mod_cast card,?_⟩
  intro h hh
  have term (x : G) : a x*a (x+h)=1-2*w x-2*w (x+h)+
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

end HadamardMultiplier

namespace Hadamard8835

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private abbrev G := ZMod 8835
private abbrev A := ZMod 15
private abbrev B := ZMod 19
private abbrev C := ZMod 31
private abbrev W := A × B × C

private def crt : G ≃+* W :=
  (ZMod.chineseRemainder (m:=15) (n:=589) (by decide)).trans
    (RingEquiv.prodCongr (RingEquiv.refl A) (ZMod.chineseRemainder (m:=19) (n:=31) (by decide)))

private def shape (u x y z t : ℤ) : A → ℤ :=
  ![u,x,x,y,x,z,y,t,x,y,z,t,y,t,t]

private theorem shape_eq (w : A → ℤ) (inv : ∀ i, w (47*i)=w i) :
    w=shape (w 0) (w 1) (w 3) (w 5) (w 7) := by
  have e2 : w 2 = w 1 := inv 1
  have e4 : w 4 = w 1 := (inv 2).trans e2
  have e8 : w 8 = w 1 := (inv 4).trans e4
  have e6 : w 6 = w 3 := inv 3
  have e12 : w 12 = w 3 := (inv 6).trans e6
  have e9 : w 9 = w 3 := (inv 12).trans e12
  have e10 : w 10 = w 5 := inv 5
  have e14 : w 14 = w 7 := inv 7
  have e13 : w 13 = w 7 := (inv 14).trans e14
  have e11 : w 11 = w 7 := (inv 13).trans e13
  funext i
  change Fin 15 at i
  fin_cases i <;> first | rfl | assumption

private theorem finiteSum15 (w : Fin 15 → ℤ) : (∑ i, w i) = w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10+(w 11+(w 12+(w 13+(w 14)))))))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

private theorem finiteSum19 (w : Fin 19 → ℤ) : (∑ i, w i) = w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10+(w 11+(w 12+(w 13+(w 14+(w 15+(w 16+(w 17+(w 18)))))))))))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

private theorem finiteSum31 (w : Fin 31 → ℤ) : (∑ i, w i) = w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10+(w 11+(w 12+(w 13+(w 14+(w 15+(w 16+(w 17+(w 18+(w 19+(w 20+(w 21+(w 22+(w 23+(w 24+(w 25+(w 26+(w 27+(w 28+(w 29+(w 30)))))))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

private theorem shape_mass (u x y z t : ℤ) :
    ∑ i, shape u x y z t i = u+4*x+4*y+2*z+4*t := by
  trans u+(x+(x+(y+(x+(z+(y+(t+(x+(y+(z+(t+(y+(t+(t))))))))))))))
  · exact finiteSum15 (fun i : ZMod 15 => shape u x y z t i)
  ring

private theorem at0 (u x y z t : ℤ) :
    HadamardProjection.corr (shape u x y z t) 0 = u*u+4*x*x+4*y*y+2*z*z+4*t*t := by
  trans u*u+(x*x+(x*x+(y*y+(x*x+(z*z+(y*y+(t*t+(x*x+(y*y+(z*z+(t*t+(y*y+(t*t+(t*t))))))))))))))
  · exact finiteSum15 (fun i : ZMod 15 => shape u x y z t i*shape u x y z t (i+0))
  ring

private theorem at1 (u x y z t : ℤ) :
    HadamardProjection.corr (shape u x y z t) 1 = u*x+x*x+3*x*y+x*z+2*y*z+3*t*y+t*x+t*z+t*t+t*u := by
  trans u*x+(x*x+(x*y+(y*x+(x*z+(z*y+(y*t+(t*x+(x*y+(y*z+(z*t+(t*y+(y*t+(t*t+(t*u))))))))))))))
  · exact finiteSum15 (fun i : ZMod 15 => shape u x y z t i*shape u x y z t (i+1))
  ring

private theorem at3 (u x y z t : ℤ) :
    HadamardProjection.corr (shape u x y z t) 3 = 2*u*y+x*x+2*x*z+3*y*y+4*t*x+2*t*z+t*t := by
  trans u*y+(x*x+(x*z+(y*y+(x*t+(z*x+(y*y+(t*z+(x*t+(y*y+(z*t+(t*t+(y*u+(t*x+(t*x))))))))))))))
  · exact finiteSum15 (fun i : ZMod 15 => shape u x y z t i*shape u x y z t (i+3))
  ring

private theorem at5 (u x y z t : ℤ) :
    HadamardProjection.corr (shape u x y z t) 5 = 2*u*z+4*x*y+4*t*x+z*z+4*t*y := by
  trans u*z+(x*y+(x*t+(y*x+(x*y+(z*z+(y*t+(t*y+(x*t+(y*t+(z*u+(t*x+(y*x+(t*y+(t*x))))))))))))))
  · exact finiteSum15 (fun i : ZMod 15 => shape u x y z t i*shape u x y z t (i+5))
  ring

private theorem sum19 (w : ZMod 19 → ℤ) (inv : ∀ i, w (47*i)=w i) :
    ∑ i, w i = w 0+9*w 1+9*w 2 := by
  have e9 : w 9 = w 1 := inv 1
  have e5 : w 5 = w 1 := (inv 9).trans e9
  have e7 : w 7 = w 1 := (inv 5).trans e5
  have e6 : w 6 = w 1 := (inv 7).trans e7
  have e16 : w 16 = w 1 := (inv 6).trans e6
  have e11 : w 11 = w 1 := (inv 16).trans e16
  have e4 : w 4 = w 1 := (inv 11).trans e11
  have e17 : w 17 = w 1 := (inv 4).trans e4
  have e18 : w 18 = w 2 := inv 2
  have e10 : w 10 = w 2 := (inv 18).trans e18
  have e14 : w 14 = w 2 := (inv 10).trans e10
  have e12 : w 12 = w 2 := (inv 14).trans e14
  have e13 : w 13 = w 2 := (inv 12).trans e12
  have e3 : w 3 = w 2 := (inv 13).trans e13
  have e8 : w 8 = w 2 := (inv 3).trans e3
  have e15 : w 15 = w 2 := (inv 8).trans e8
  trans w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10+(w 11+(w 12+(w 13+(w 14+(w 15+(w 16+(w 17+(w 18))))))))))))))))))
  · exact finiteSum19 (fun i : ZMod 19 => w i)
  rw [e9,e5,e7,e6,e16,e11,e4,e17,e18,e10,e14,e12,e13,e3,e8,e15]
  ring

private theorem sum31 (w : ZMod 31 → ℤ) (inv : ∀ i, w (47*i)=w i) :
    ∑ i, w i = w 0+5*w 1+5*w 3+5*w 5+5*w 7+5*w 11+5*w 15 := by
  have e16 : w 16 = w 1 := inv 1
  have e8 : w 8 = w 1 := (inv 16).trans e16
  have e4 : w 4 = w 1 := (inv 8).trans e8
  have e2 : w 2 = w 1 := (inv 4).trans e4
  have e17 : w 17 = w 3 := inv 3
  have e24 : w 24 = w 3 := (inv 17).trans e17
  have e12 : w 12 = w 3 := (inv 24).trans e24
  have e6 : w 6 = w 3 := (inv 12).trans e12
  have e18 : w 18 = w 5 := inv 5
  have e9 : w 9 = w 5 := (inv 18).trans e18
  have e20 : w 20 = w 5 := (inv 9).trans e9
  have e10 : w 10 = w 5 := (inv 20).trans e20
  have e19 : w 19 = w 7 := inv 7
  have e25 : w 25 = w 7 := (inv 19).trans e19
  have e28 : w 28 = w 7 := (inv 25).trans e25
  have e14 : w 14 = w 7 := (inv 28).trans e28
  have e21 : w 21 = w 11 := inv 11
  have e26 : w 26 = w 11 := (inv 21).trans e21
  have e13 : w 13 = w 11 := (inv 26).trans e26
  have e22 : w 22 = w 11 := (inv 13).trans e13
  have e23 : w 23 = w 15 := inv 15
  have e27 : w 27 = w 15 := (inv 23).trans e23
  have e29 : w 29 = w 15 := (inv 27).trans e27
  have e30 : w 30 = w 15 := (inv 29).trans e29
  trans w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10+(w 11+(w 12+(w 13+(w 14+(w 15+(w 16+(w 17+(w 18+(w 19+(w 20+(w 21+(w 22+(w 23+(w 24+(w 25+(w 26+(w 27+(w 28+(w 29+(w 30))))))))))))))))))))))))))))))
  · exact finiteSum31 (fun i : ZMod 31 => w i)
  rw [e16,e8,e4,e2,e17,e24,e12,e6,e18,e9,e20,e10,e19,e25,e28,e14,e21,e26,e13,e22,e23,e27,e29,e30]
  ring

private def contract (F : W → ℤ) (a : A) := ∑ b : B, ∑ c : C, F (a,b,c)

private theorem projection_data (F : W → ℤ)
    (mass : ∑ w, F w = 1)
    (corr : ∀ h : W, HadamardProjection.corr F h = -1 + (if h=0 then 8836 else 0)) :
    (∑ a, contract F a)=1 ∧
      ∀ h : A, HadamardProjection.corr (contract F) h = -589+(if h=0 then 8836 else 0) := by
  let p := AddMonoidHom.fst A (B × C)
  have convert : HadamardProjection.mass p F = contract F := by
    funext a
    simp only [HadamardProjection.mass,contract,p,Fintype.sum_prod_type,AddMonoidHom.fst]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h; simp [h]
    · simp
  have sizes (a : A) : (∑ w : W, if p w=a then (1:ℤ) else 0)=589 := by
    simp only [p,Fintype.sum_prod_type,AddMonoidHom.fst]
    rw [Finset.sum_eq_single a]
    · simp [ZMod.card,B,C]
    · intro b _ h; simp [h]
    · simp
  constructor
  · simpa only [contract,Fintype.sum_prod_type] using mass
  · intro h
    rw [← convert]
    exact HadamardProjection.projected_difference p F 589 (-1) 8836 sizes corr h

private theorem central_sum (g : A → ℤ) (invariance : ∀ a, g (47*a)=g a)
    (odd : ∀ a, Odd (g a)) (mass : ∑ a, g a=1)
    (corr : ∀ h : A, HadamardProjection.corr g h = -589+(if h=0 then 8836 else 0)) :
    g 0= -5 := by
  let u := g 0
  let x := g 1
  let y := g 3
  let z := g 5
  let t := g 7
  have form : g=shape u x y z t := shape_eq g invariance
  have h0 := corr 0
  have h1 := corr 1
  have h3 := corr 3
  have h5 := corr 5
  rw [form,shape_mass] at mass
  rw [form,at0] at h0
  rw [form,at1] at h1
  rw [form,at3] at h3
  rw [form,at5] at h5
  have a1 : (1:A) ≠ 0 := by decide
  have a3 : (3:A) ≠ 0 := by decide
  have a5 : (5:A) ≠ 0 := by decide
  norm_num [a1,a3,a5] at h0 h1 h3 h5
  have e3 : ((u+4*y)-(2*x+z+2*t))^2=8836 := by
    linear_combination h0+4*h3-4*h1-h5
  have e5 : ((u+2*z)-(x+y+t))^2=8836 := by
    linear_combination h0+2*h5-2*h1-h3
  obtain ⟨h₃,h₅⟩ := axes (u+4*y) (2*x+z+2*t) (u+2*z) (x+y+t)
    (by linarith) (by linarith) e3 e5
  exact origin_sum u x y z t h₃ h₅ mass (by linear_combination h0) (odd 3) (odd 1) (odd 7)

/-- A normalized perfect binary sequence of length 8835 cannot be invariant
under multiplication by 47. The sign convention gives total sum one. -/
theorem no_normalized_sequence (f : ZMod 8835 → ℤ)
    (signs : ∀ x, f x=1 ∨ f x= -1) (mass : ∑ x, f x=1)
    (corr : ∀ h : ZMod 8835, h≠0 → ∑ x, f x*f (x+h)= -1)
    (inv : ∀ x, f (47*x)=f x) : False := by
  let F : W → ℤ := fun w => f (crt.symm w)
  have Fsign (w : W) : F w=1 ∨ F w= -1 := signs _
  have Fsum : ∑ w, F w=1 := by
    calc ∑ w, F w = ∑ x, f x := Fintype.sum_equiv crt.symm.toEquiv _ _ (fun _ => rfl)
         _ = 1 := mass
  have Fcorr (h : W) : HadamardProjection.corr F h = -1+(if h=0 then 8836 else 0) := by
    by_cases hz : h=0
    · subst h
      have squares (w : W) : F w*F w=1 := by rcases Fsign w with h|h <;> rw [h] <;> decide
      simp [HadamardProjection.corr,squares,Fintype.card_prod,ZMod.card,W,A,B,C]
    · have hz' : crt.symm h ≠ 0 := fun hh => hz (crt.symm.injective (hh.trans (map_zero _).symm))
      calc HadamardProjection.corr F h = ∑ x, f x*f (x+crt.symm h) := by
             apply Fintype.sum_equiv crt.symm.toEquiv
             intro w
             simp [F,map_add]
           _ = _ := by simp [corr _ hz',hz]
  have cast47 : crt.symm (47:W)=(47:G) := map_natCast crt.symm 47
  have Fi (w : W) : F (47*w)=F w := by simpa [F,cast47] using inv (crt.symm w)
  have powers (n : ℕ) (w : W) : F ((47:W)^n*w)=F w := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,Fi,ih]
  have ka : (47:W)^45=(47,1,1) := by decide +kernel
  have kb : (47:W)^100=(1,47,1) := by decide +kernel
  have kc : (47:W)^36=(1,1,47) := by decide +kernel
  have ia (a : A) (b : B) (c : C) : F (47*a,b,c)=F (a,b,c) := by
    have h := powers 45 (a,b,c)
    rw [ka] at h
    simpa using h
  have ib (a : A) (b : B) (c : C) : F (a,47*b,c)=F (a,b,c) := by
    have h := powers 100 (a,b,c)
    rw [kb] at h
    simpa using h
  have ic (a : A) (b : B) (c : C) : F (a,b,47*c)=F (a,b,c) := by
    have h := powers 36 (a,b,c)
    rw [kc] at h
    simpa using h
  have gi (a : A) : contract F (47*a)=contract F a := by simp only [contract,ia]
  have oddg (a : A) : Odd (contract F a) := by
    have each (w : W) : ((F w : ℤ) : ZMod 2)=1 := by
      rcases Fsign w with h|h <;> rw [h] <;> decide
    have mod2 : ((contract F a : ℤ) : ZMod 2)=1 := by
      simp only [contract,Int.cast_sum,each,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
      decide +kernel
    have dvd : (2:ℤ) ∣ contract F a-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast
      rw [mod2]
      simp)
    obtain ⟨k,hk⟩ := dvd
    exact ⟨k,by omega⟩
  obtain ⟨gm,gc⟩ := projection_data F Fsum Fcorr
  have origin := central_sum (contract F) gi oddg gm gc
  let w (b : B) := ∑ c : C, F (0,b,c)
  have wi (b : B) : w (47*b)=w b := by simp only [w,ib]
  have decomp := sum19 w wi
  have rem (b : B) : (5:ℤ) ∣ w b-F (0,b,0) := by
    have hh := sum31 (fun c => F (0,b,c)) (fun c => ic 0 b c)
    refine ⟨F (0,b,1)+F (0,b,3)+F (0,b,5)+F (0,b,7)+F (0,b,11)+F (0,b,15), ?_⟩
    dsimp [w]
    linarith
  obtain ⟨r0,h0⟩ := rem 0
  obtain ⟨r1,h1⟩ := rem 1
  obtain ⟨r2,h2⟩ := rem 2
  apply fiber_mod_five _ _ _ (Fsign (0,0,0)) (Fsign (0,1,0)) (Fsign (0,2,0))
  refine ⟨-1-r0-9*r1-9*r2, ?_⟩
  change (∑ b, w b)= -5 at origin
  linarith

#print axioms no_normalized_sequence

end Hadamard8835

namespace Hadamard8835

/-- The cyclic parameter row of Baumert and Gordon, Table 5. -/
theorem no_difference_set (D : Finset (ZMod 8835)) (size : D.card=4417)
    (counts : ∀ h : ZMod 8835, h≠0 →
      (∑ x : ZMod 8835, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=2208) : False := by
  obtain ⟨f,fs,fm,fc,fi⟩ := HadamardMultiplier.normalized_from_difference_set D size counts
  exact no_normalized_sequence f fs fm fc fi

/-- A sign sequence of this length necessarily has an off-peak
    autocorrelation different from minus one. -/
theorem no_ideal_sequence (f : ZMod 8835 → ℤ) (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : ZMod 8835, h≠0 → ∑ x, f x*f (x+h)= -1) : False := by
  obtain ⟨D,hs,hc⟩ := HadamardMultiplier.difference_set_from_ideal f signs corr
  exact no_difference_set D hs hc

#print axioms no_difference_set
#print axioms no_ideal_sequence

end Hadamard8835
