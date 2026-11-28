import Mathlib

namespace Hadamard9423Base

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


end Hadamard9423Base

namespace Hadamard9423Projection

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


end Hadamard9423Projection

namespace Hadamard9423Multiplier

abbrev G := ZMod 9423
abbrev GroupRing (T : Type*) [Semiring T] := AddMonoidAlgebra T G
noncomputable def push (T : Type*) [Semiring T] : GroupRing T →+* GroupRing T :=
  AddMonoidAlgebra.mapDomainRingHom T (nsmulAddMonoidHom 1135)
private abbrev K := ZMod 2
private abbrev L := ZMod 4
private def redScalar : L →+* K := ZMod.castHom (by decide : 2 ∣ 4) K
private noncomputable def red : GroupRing L →+* GroupRing K :=
  AddMonoidAlgebra.mapRingHom G redScalar
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private instance : Fact (Nat.Prime 31) := ⟨by decide⟩
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000
private theorem sum_single_coeff {T : Type*} [Semiring T] (u : GroupRing T) :
    ∑ i : G, AddMonoidAlgebra.single i (u.coeff i) = u := by
  classical
  ext i
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]

private theorem frobenius (p e : ℕ) [Fact p.Prime] (a : GroupRing (ZMod p)) :
    a^(p^e) = ∑ i : G, AddMonoidAlgebra.single (((p^e:ℕ):G)*i) (a.coeff i) := by
  have : CharP (GroupRing (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (GroupRing (ZMod p))).injective p
  conv_lhs => rw [← sum_single_coeff a]
  rw [sum_pow_char_pow p e]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  exact congrArg (AddMonoidAlgebra.single _) (by simpa only [ZMod.card] using FiniteField.pow_card_pow e (a.coeff i))

private theorem field_action (p e : ℕ) [Fact p.Prime] (he : ((p^e:ℕ):G)=1135)
    (a : GroupRing (ZMod p)) : push _ a=a^(p^e) := by
  rw [frobenius,he]
  conv_lhs => arg 2; rw [←sum_single_coeff a]
  simp [push,AddMonoidAlgebra.mapDomainRingHom_apply,nsmul_eq_mul]

private theorem prime_lift (p e : ℕ) [Fact p.Prime] (he : ((p^e:ℕ):G)=1135) (ht : 1 ≤ p^e)
    (a b : GroupRing (ZMod p)) (hab : a*b=0) : push _ a*b=0 := by
  rw [field_action p e he,show p^e=(p^e-1)+1 by omega,pow_succ,mul_assoc,hab,mul_zero]

private theorem reduce_push (a : GroupRing L) : red (push L a)=(red a)^(2^720) := by
  have comm := DFunLike.congr_fun
    (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom redScalar (nsmulAddMonoidHom (α:=G) 1135)) a
  change red (push L a)=push K (red a) at comm
  rw [comm,field_action 2 720 (by decide)]
private theorem multiple (a : GroupRing L) (h : red a=0) :
    ∃ A : GroupRing L, a=2*A := by
  have scalar : ∀ r : L, redScalar r=0 → r=2*((r.val/2 : ℕ) : L) := by decide
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun i => (((a.coeff i).val/2 : ℕ):L))),?_⟩
  ext i
  have h' := congrArg (fun u : GroupRing K => u.coeff i) h
  change redScalar (a.coeff i)=0 at h'
  change a.coeff i = (((2 : ℕ) : GroupRing L) * _).coeff i
  rw [AddMonoidAlgebra.coeff_natCast_mul]
  exact scalar _ h'

theorem lift_in_group_ring (a b : GroupRing (ZMod 4)) (h : a*b=0) :
    push (ZMod 4) a * b=0 := by
  let q := 2^1044
  have ret : (red b)^q=red b := by
    rw [show q=2^1044 by rfl, frobenius 2]
    have qmod : (((2^1044:ℕ):G))=1 := by decide
    simp only [qmod,one_mul]
    exact sum_single_coeff _
  obtain ⟨A,hA⟩ := multiple (push L a-a^(2^720)) (by simp [reduce_push])
  obtain ⟨C,hC⟩ := multiple (b^(2^720)-push L b) (by simp [reduce_push])
  obtain ⟨B,hB⟩ := multiple (b^q-b) (by simp [ret])
  apply Hadamard9423Base.frobenius_square_lift a b 2 (push L a) (push L b) A C B (2^720) q
  · decide
  · decide
  · have hz : (2:L)*2=0 := by decide
    simpa only [map_mul,map_ofNat,map_zero] using congrArg (algebraMap L (GroupRing L)) hz
  · exact h
  · rw [← map_mul,h,map_zero]
  · linear_combination hA
  · linear_combination hC
  · linear_combination hB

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

private def times1135 : G ≃ G where
  toFun x := 1135*x
  invFun x := 7912*x
  left_inv x := by
    change 7912*(1135*x)=x
    rw [←mul_assoc,show (7912:G)*1135=1 by decide,one_mul]
  right_inv x := by
    change 1135*(7912*x)=x
    rw [←mul_assoc,show (1135:G)*7912=1 by decide,one_mul]

private theorem centering (w : G → ℤ) (m : G ≃ G) (mass : ∑ x,w x=4711) (h : G) :
    ∑ x, (9423*w x-4711)*(9423*w (m x+h)-4711) =
    9423^2*(∑ x,w x*w (m x+h)) - 9423*4711^2 := by
  have shifted : (∑ x, w (m x+h))=4711 := by
    rw [←mass]
    exact Fintype.sum_equiv (m.trans (Equiv.addRight h)) _ _ (by intros; rfl)
  have sep (x : G) : (9423*w x-4711)*(9423*w (m x+h)-4711) =
      9423^2*(w x*w (m x+h))-9423*4711*w x-9423*4711*w (m x+h)+4711^2 := by ring
  simp_rw [sep]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,mass,shifted]
  simp [ZMod.card]

private theorem one_modulus (d : ℕ) [NeZero d] (hz : (2356:ZMod d)=0)
    (move : ∀ a b : GroupRing (ZMod d), a*b=0 → push _ a*b=0)
    (w : G → ℤ) (mass : ∑ x, w x=4711)
    (corr : ∀ h : G, ∑ x, w x*w (x+h)=2355+(if h=0 then 2356 else 0))
    (h : G) : (d:ℤ) ∣ (∑ x, w x*w (1135*x+h))-2355 := by
  let v (x : G) : ZMod d := ((9423*w x-4711:ℤ):ZMod d)
  have casted (m : G ≃ G) (t : G) :
      ∑ x, v x*v (m x+t) = ((9423:ZMod d)^2* ((∑ x,w x*w (m x+t):ℤ):ZMod d) - 9423*4711^2) := by
    have hc := congrArg (fun a : ℤ => (a:ZMod d)) (centering w m mass t)
    simpa only [Int.cast_sum,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,v] using hc
  have c₁ : (9423:ZMod d)= -1 := by linear_combination 4*hz
  have c₂ : (4711:ZMod d)= -1 := by linear_combination 2*hz
  have c₃ : (2355:ZMod d)= -1 := by linear_combination hz
  have orig (t : G) : ∑ x, v x * v (x+t)=0 := by
    have cent := casted (Equiv.refl G) t
    simp only [Equiv.refl_apply,corr,c₁,c₂] at cent
    rw [cent]
    by_cases ht : t=0
    · simp only [ht, ↓reduceIte,Int.cast_add,Int.cast_ofNat,add_zero,c₃,hz]
      ring
    · simp only [ht, ↓reduceIte,Int.cast_ofNat,add_zero,c₃]
      ring
  have zero : poly (fun x : G => -x) v * poly id v=0 := by
    change poly (fun x : G => -(id x)) v * poly id v=0
    rw [corr_product]
    simp [poly,orig]
  have lift := move _ _ zero
  have moved : push (ZMod d) (poly (fun x : G => -x) v)=poly (fun x : G => -(1135*x)) v := by
    simp [poly,push,AddMonoidAlgebra.mapDomainRingHom_apply,nsmul_eq_mul]
  rw [moved,corr_product (fun x : G => 1135*x)] at lift
  have component := congrArg (fun a : GroupRing (ZMod d) => a.coeff h) lift
  simp [poly,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at component
  have eq := casted times1135 h
  change (∑ x, v x*v (1135*x+h)) = (9423:ZMod d)^2*((∑ x,w x*w (1135*x+h):ℤ):ZMod d)-9423*4711^2 at eq
  rw [component,c₁,c₂] at eq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_ofNat,c₃]
  linear_combination -eq

theorem mixed_congruence (w : G → ℤ) (mass : ∑ x, w x=4711)
    (corr : ∀ h : G, ∑ x, w x*w (x+h)=2355+(if h=0 then 2356 else 0))
    (h : G) : (2356:ℤ) ∣ (∑ x, w x*w (1135*x+h))-2355 := by
  have h₄ := one_modulus 4 (by decide) lift_in_group_ring w mass corr h
  have h₁₉ := one_modulus 19 (by decide) (prime_lift 19 39 (by decide) (by decide)) w mass corr h
  have h₃₁ := one_modulus 31 (by decide) (prime_lift 31 18 (by decide) (by decide)) w mass corr h
  have c₁ : IsCoprime (4:ℤ) 19 := ⟨5,-1,by decide⟩
  have c₂ : IsCoprime (76:ℤ) 31 := ⟨-11,27,by decide⟩
  exact c₂.mul_dvd (c₁.mul_dvd h₄ h₁₉) h₃₁

#print axioms mixed_congruence

/-- The classical multiplier for these parameters, stated for the original
    indicator on all 9423 positions. -/
theorem multiplier_shift (w : G → ℤ) (binary : ∀ x, w x=0 ∨ w x=1)
    (mass : ∑ x, w x=4711)
    (corr : ∀ h : G, ∑ x, w x*w (x+h)=2355+(if h=0 then 2356 else 0)) :
    ∃ g : G, ∀ x, w (1135*x+g)=w x := by
  classical
  let c (h : G) := ∑ x, w x*w (1135*x+h)
  have tr (t : G) : ∑ h, w (t+h)=4711 := by
    rw [← mass]; exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (by intros; rfl)
  have sumc : ∑ h, c h=4711^2 := by
    simp only [c]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, tr]
    rw [← Finset.sum_mul,mass]
    decide
  have pair (x y : G) : ∑ h, w (1135*x+h)*w (1135*y+h)=2355+(if x=y then 2356 else 0) := by
    have equ : (1135*y-1135*x:G)=0 ↔ x=y := by
      rw [sub_eq_zero]
      exact ⟨fun hh => (times1135.injective hh).symm, fun hh => by rw [hh]⟩
    have hcorr := corr (1135*y-1135*x)
    simp only [equ] at hcorr
    rw [← hcorr]
    apply Fintype.sum_equiv (Equiv.addLeft (1135*x))
    intro t
    simp only [Equiv.coe_addLeft]
    congr 2
    abel
  have energy : ∑ h, (c h)^2=2355*4711^2+2356*4711 := by
    have exp (h : G) : (c h)^2=∑ x,∑ y, w x*w y*(w (1135*x+h)*w (1135*y+h)) := by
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
      _ = ∑ x, ∑ y, w x*w y*(2355+(if x=y then 2356 else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        simp_rw [←Finset.mul_sum,pair]
      _ = ∑ x, (w x*4711*2355 + w x*w x*2356) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,mass,mul_ite]
      _ = _ := by
        have idem (x : G) : w x*w x=w x := by rcases binary x with h|h <;> simp [h]
        simp_rw [idem]
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,mass]
        ring
  choose z hz using (mixed_congruence w mass corr)
  have rep (h : G) : c h=2356*z h+2355 := by have h' := hz h; change c h-2355=_ at h'; omega
  have zmass : ∑ h, z h=1 := by
    simp_rw [rep] at sumc
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at sumc
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at sumc
    norm_num at sumc
    omega
  have zenergy : ∑ h, (z h)^2=1 := by
    have expand (h : G) : (c h)^2=2356^2*(z h)^2+(2*2356*2355)*z h+2355^2 := by rw [rep]; ring
    simp_rw [expand] at energy
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,zmass] at energy
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at energy
    norm_num at energy
    omega
  obtain ⟨g,hg,_⟩ := Hadamard9423Base.single_point z zmass zenergy
  have cg : c g=4711 := by rw [rep,hg]; decide
  refine ⟨g,?_⟩
  have moved : ∑ x, w (1135*x+g)=4711 := by
    rw [←mass]
    exact Fintype.sum_equiv (times1135.trans (Equiv.addRight g)) _ _ (by intros; rfl)
  have diff (x : G) : (w (1135*x+g)-w x)^2 = w (1135*x+g) + w x -2*(w x*w (1135*x+g)) := by
    rcases binary x with f|f <;> rcases binary (1135*x+g) with t|t <;> rw [f,t] <;> decide
  have zero : ∑ x, (w (1135*x+g)-w x)^2=0 := by
    simp_rw [diff]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,moved,mass]
    change 4711+4711-2*c g=0
    rw [cg]; decide
  intro x
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w (1135*j+g)-w j))).mp zero x (Finset.mem_univ x)
  nlinarith [sq_eq_zero_iff.mp h]

#print axioms multiplier_shift

/-- The input is an ordinary subset of the cyclic group with the specified
    cardinality and difference multiplicities. The output is a translate
    of its signed indicator, fixed by multiplication by 1135. -/
theorem normalized_from_difference_set (D : Finset G) (size : D.card=4711)
    (counts : ∀ h : G, h≠0 →
      (∑ x : G, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=2355) :
    ∃ f : G → ℤ, (∀ x, f x=1 ∨ f x= -1) ∧
      (∑ x, f x=1) ∧ (∀ h : G, h≠0 → ∑ x, f x*f (x+h)= -1) ∧
      (∀ x, f (1135*x)=f x) := by
  classical
  let w (x : G) : ℤ := if x∈D then 1 else 0
  have binary (x : G) : w x=0 ∨ w x=1 := by by_cases hx : x∈D <;> simp [w,hx]
  have mass : ∑ x,w x=4711 := by simp [w,size]
  have corr (h : G) : ∑ x,w x*w (x+h)=2355+(if h=0 then 2356 else 0) := by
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
  let B : G := ∑ x : G, x*(w x:G)
  let s : G := -2*B
  have massG : ∑ x : G, (w x:G)=4711 := by exact_mod_cast congrArg (fun n : ℤ => (n:G)) mass
  let aff := times1135.trans (Equiv.addRight g)
  have bary : (∑ x : G,(1135*x+g)*(w x:G))=B := by
    calc
      _ = ∑ x : G,(1135*x+g)*(w (1135*x+g):G) := by simp_rw [move]
      _ = B := Fintype.sum_equiv aff _ _ (by intros; rfl)
  have lin : 1135*B+g*4711=B := by
    simpa only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum,massG,B] using bary
  have kg : (2:G)*4711= -1 := by decide
  have hs : 1135*s+g=s := by
    dsimp [s]
    linear_combination -2*lin + g*kg
  have rel (x : G) : 1135*(x+s)+g=1135*x+s := by linear_combination hs
  have tr (t : G) : (∑ x, w (x+t)) =4711 := by
    rw [←mass]; exact Fintype.sum_equiv (Equiv.addRight t) _ _ (by intros; rfl)
  refine ⟨fun x => 1-2*w (x+s),?_,?_,?_,?_⟩
  · intro x; rcases binary (x+s) with hx|hx <;> simp [hx]
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,tr]
    simp [ZMod.card]
  · intro h hh
    have diff : (∑ x, w (x+s)*w (x+h+s))=2355 := by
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
    change 1-2*w (1135*x+s)=1-2*w (x+s)
    rw [←rel,move]

#print axioms normalized_from_difference_set

/-- Conversely, an ideal sign sequence would supply exactly the smaller
    difference set used in the existence question. -/
theorem difference_set_from_ideal (f : G → ℤ) (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : G, h≠0 → ∑ x, f x*f (x+h)= -1) :
    ∃ D : Finset G, D.card=4711 ∧ ∀ h : G, h≠0 →
      (∑ x : G, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=2355 := by
  classical
  have full (h : G) : (∑ x,f x*f (x+h))= -1+(if h=0 then 9424 else 0) := by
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
  have wm : ∑ x,w x=4711 := by
    simp_rw [rel] at amass
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at amass
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at amass
    omega
  have card : (D.card:ℤ)=4711 := by simpa [w] using wm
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

end Hadamard9423Multiplier

namespace CyclicHadamard9423

/-- The magnitude of a single signed row after imposing the full multiplier. -/
theorem row_square (x : ℤ) (h : x ^ 2 ≤ 9075)
    (r : x % 58 = 1 ∨ x % 58 = 57) :
    x ^ 2 = 1 ∨ x ^ 2 = 3249 ∨ x ^ 2 = 3481 := by
  have lo : -95 ≤ x := by
    by_contra! bad
    have b : x ≤ -96 := by omega
    nlinarith [sq_nonneg (x + 96)]
  have hi : x ≤ 95 := by
    by_contra! bad
    have b : 96 ≤ x := by omega
    nlinarith [sq_nonneg (x - 96)]
  have : x = -59 ∨ x = -57 ∨ x = -1 ∨ x = 1 ∨ x = 57 ∨ x = 59 := by omega
  rcases this with h | h | h | h | h | h <;> subst x <;> norm_num

/-- No 27 signed row sums have both the prescribed norm and multiplier residues. -/
theorem no_signed_profile (s : Fin 27 → ℤ)
    (norm : ∑ i, s i ^ 2 = 9075)
    (residue : ∀ i, s i % 58 = 1 ∨ s i % 58 = 57) : False := by
  let a (i : Fin 27) : ℤ := if s i ^ 2 = 3249 then 1 else 0
  let b (i : Fin 27) : ℤ := if s i ^ 2 = 3481 then 1 else 0
  have row (i : Fin 27) : s i ^ 2 = 1 + 3248 * a i + 3480 * b i := by
    have h : s i ^ 2 ≤ ∑ j, s j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (s j)) (Finset.mem_univ i)
    rw [norm] at h
    rcases row_square (s i) h (residue i) with h | h | h <;> simp [a, b, h]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ row i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at total
  rw [norm] at total
  have ha : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ ↦ by dsimp [a]; split <;> decide)
  have hb : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ ↦ by dsimp [b]; split <;> decide)
  have low : 3 ≤ (∑ i, a i) + ∑ i, b i := by omega
  omega

#print axioms row_square
#print axioms no_signed_profile

end CyclicHadamard9423

namespace Hadamard9423

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private abbrev Q := ZMod 349
private abbrev Labels := Option (Fin 12 × Fin 29)

/-- Zero is fixed. The remaining field elements are twelve free orbits. -/
private def point : Labels → Q
  | none => 0
  | some (i,j) => 1135^j.val * 2^i.val

private theorem covers : Finset.univ.image point = Finset.univ := by decide +kernel

private noncomputable def orbitEquiv : Labels ≃ Q := Equiv.ofBijective point (by
  have sur : Function.Surjective point := by
    intro x
    have h : x ∈ Finset.univ.image point := by rw [covers]; simp
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp h
    exact ⟨s,hs⟩
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur, by decide +kernel⟩)

private theorem row_residue (w : Q → ℤ) (signs : ∀ x, w x=1 ∨ w x= -1)
    (inv : ∀ x, w (1135*x)=w x) :
    (∑ x, w x) % 58=1 ∨ (∑ x, w x) % 58=57 := by
  have powers (j : ℕ) (x : Q) : w (1135^j*x)=w x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc,inv,ih]
  have unpack : (∑ x, w x)=w 0 + 29*(∑ i : Fin 12, w (2^i.val)) := by
    calc (∑ x, w x) = ∑ s : Labels, w (point s) :=
           (Fintype.sum_equiv orbitEquiv _ _ (fun _ => rfl)).symm
         _ = _ := by
           rw [Fintype.sum_option]
           simp only [point,Fintype.sum_prod_type,powers,Finset.sum_const,Finset.card_univ,
             Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
  have parity : ((∑ i : Fin 12, w (2^i.val) : ℤ) : ZMod 2)=0 := by
    have each (x : Q) : ((w x : ℤ) : ZMod 2)=1 := by
      rcases signs x with h|h <;> rw [h] <;> decide
    simp only [Int.cast_sum,each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide +kernel
  obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp parity
  rcases signs 0 with h|h <;> omega

/-- The moment obstruction works for any group of order 27 in the first
coordinate. Its particular cyclic decomposition is immaterial. -/
theorem no_product_sequence {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (size : Fintype.card A=27) (F : A × ZMod 349 → ℤ)
    (signs : ∀ w, F w=1 ∨ F w= -1)
    (corr : ∀ h : A × ZMod 349, h≠0 → ∑ w, F w*F (w+h)= -1)
    (inv : ∀ a b, F (a,1135*b)=F (a,b)) : False := by
  let p := AddMonoidHom.fst A Q
  let s (a : A) := ∑ b : Q, F (a,b)
  have contract : Hadamard9423Projection.mass p F = s := by
    funext a
    simp only [s,Hadamard9423Projection.mass,p,Fintype.sum_prod_type,AddMonoidHom.fst]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h; simp [h]
    · simp
  have sizes (a : A) : (∑ w : A × Q, if p w=a then (1:ℤ) else 0)=349 := by
    simp only [p,Fintype.sum_prod_type,AddMonoidHom.fst]
    rw [Finset.sum_eq_single a]
    · simp [Q,ZMod.card]
    · intro b _ h; simp [h]
    · simp
  have full (h : A × Q) : Hadamard9423Projection.corr F h= -1+(if h=0 then 9424 else 0) := by
    by_cases hz : h=0
    · subst h
      have squares (w : A × Q) : F w*F w=1 := by rcases signs w with h|h <;> rw [h] <;> decide
      simp [Hadamard9423Projection.corr,squares,Fintype.card_prod,Q,ZMod.card,size]
    · simpa [Hadamard9423Projection.corr,hz] using corr h hz
  have e := Hadamard9423Projection.projected_difference p F 349 (-1) 9424 sizes full 0
  rw [contract] at e
  have energy : (∑ a, s a^2)=9075 := by
    simpa [Hadamard9423Projection.corr,pow_two] using e
  let labels := Fintype.equivFinOfCardEq size
  apply CyclicHadamard9423.no_signed_profile (fun i => s (labels.symm i))
  · calc _ = ∑ a, s a^2 := Fintype.sum_equiv labels.symm _ _ (fun _ => rfl)
         _ = 9075 := energy
  · intro i
    exact row_residue (fun b => F (labels.symm i,b)) (fun b => signs _) (inv _)

/-- The cyclic specialization, directly in the original residue ring. -/
theorem no_normalized_sequence (f : ZMod 9423 → ℤ)
    (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : ZMod 9423, h≠0 → ∑ x, f x*f (x+h)= -1)
    (inv : ∀ x, f (1135*x)=f x) : False := by
  let e := ZMod.chineseRemainder (m:=27) (n:=349) (by decide)
  let F (w : ZMod 27 × Q) := f (e.symm w)
  apply no_product_sequence (A:=ZMod 27) (ZMod.card _) F
  · intro w; exact signs _
  · intro h hz
    have nz : e.symm h≠0 := fun hh => hz (e.symm.injective (hh.trans (map_zero _).symm))
    calc ∑ w, F w*F (w+h) = ∑ x, f x*f (x+e.symm h) := by
           apply Fintype.sum_equiv e.symm.toEquiv
           intro w
           simp [F,map_add]
         _ = -1 := corr _ nz
  · intro a b
    have z : (1135:ZMod 27)=1 := by decide
    have cast : e.symm (1135 : ZMod 27 × Q) = (1135:ZMod 9423) := map_natCast e.symm 1135
    have h : F ((1135:ZMod 27 × Q)*(a,b))=F (a,b) := by simpa [F,cast] using inv (e.symm (a,b))
    change F ((1135:ZMod 27)*a,(1135:Q)*b)=_ at h
    simpa [z] using h

#print axioms no_product_sequence
#print axioms no_normalized_sequence

end Hadamard9423

namespace Hadamard9423

/-- The cyclic parameter row of Baumert and Gordon, Table 5. -/
theorem no_difference_set (D : Finset (ZMod 9423)) (size : D.card=4711)
    (counts : ∀ h : ZMod 9423, h≠0 →
      (∑ x : ZMod 9423, if x∈D ∧ x+h∈D then (1:ℤ) else 0)=2355) : False := by
  obtain ⟨f,fs,_,fc,fi⟩ := Hadamard9423Multiplier.normalized_from_difference_set D size counts
  exact no_normalized_sequence f fs fc fi

/-- A sign sequence of this length necessarily has an off-peak
    autocorrelation different from minus one. -/
theorem no_ideal_sequence (f : ZMod 9423 → ℤ) (signs : ∀ x, f x=1 ∨ f x= -1)
    (corr : ∀ h : ZMod 9423, h≠0 → ∑ x, f x*f (x+h)= -1) : False := by
  obtain ⟨D,hs,hc⟩ := Hadamard9423Multiplier.difference_set_from_ideal f signs corr
  exact no_difference_set D hs hc

#print axioms no_difference_set
#print axioms no_ideal_sequence

end Hadamard9423
