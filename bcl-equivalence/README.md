STATUS: PROVED

# Counting equivalence classes of the Budaghyan–Carlet–Leander APN binomials

In dimension 60, one construction gives eight classes of almost perfect nonlinear (APN) maps and the other gives eight more. None coincide. In every common admissible dimension $12t$ their union has exactly $4\varphi(t)$ classes, where $\varphi$ is Euler’s totient.

The two families of Lilya Budaghyan, Claude Carlet and Gregor Leander each have exactly $\varphi(k)$ extended affine (EA) classes in dimensions $3k$ and $4k$ respectively. At each fixed Frobenius step there are exactly two. These counts are unchanged under Carlet–Charpin–Zinoviev (CCZ) equivalence.

The four classes in dimension twelve already appear in [Budaghyan, Ivković and Kaleyski, *Triplicate functions*, Table 5](https://doi.org/10.1007/s12095-022-00587-2). Our result counts the classes for arbitrary admissible parameters and proves that the two families stay disjoint in every common dimension.

Take $m=3$ or $4$, $k\ge3$ coprime to $m$, $n=mk$ and $s$ prime to $n$ with $1\le s<n$. Put $q=2^k$, $i=sk\bmod m$, and work over the binary field of size $2^n$. For every norm-one coefficient $r$ over the field of size $q$ such that $r^{(2^n-1)/(2^m-1)}$ has order $2^m-1$, consider

$$
x^{1+2^s}+r x^{q^i+2^s q^{m-i}}.
$$

Within either family the count ranges over $s$ and $r$ together. Two maps at the same step are equivalent exactly when their displayed coefficient powers are conjugate under Frobenius. To compare different steps, reduce them modulo $k$ up to sign. Distinct residues up to sign give inequivalent maps. For matching residues use the step changes in the proof, then apply the fixed-step test. When both families exist in the same dimension, necessarily $n=12t$ with $\gcd(t,6)=1$. In that case every three-layer map is inequivalent to every four-layer map.

The original constructions use generators of the norm-one group. [Bierbrauer, Theorem 1](https://doi.org/10.1007/s10623-008-9227-1) already gives the sufficient condition on coefficient powers. We recover that condition by scaling and count the equivalence classes. [Three-layer construction, ePrint 2006/445, Corollaries 3 and 4](https://opencryptology.org/2006/445.pdf#page=13) · [Four-layer construction, ePrint 2006/428, Theorem 1](https://opencryptology.org/2006/428.pdf#page=5) · [Joint journal article](https://doi.org/10.1109/TIT.2008.928275) · [Göloğlu and Kölsch, arXiv:2111.04197](https://arxiv.org/abs/2111.04197)

## Main argument

For $m=3$ or $4$, take $k\ge3$ prime to $m$, $n=mk$, $s$ a unit modulo $n$, $q=2^k$, $h=2^s$, $i=ks\bmod m$, $D=2^m-1$, $M=2^n-1$. In $K=\mathbb F_{2^n}$ let $U$ be the norm-one subgroup over $\mathbb F_q$ and assume $r\in U$ has primitive phase $z=r^{M/D}$ of order $D$. Normalize to

$$
F_{s,r}(x)=x^{1+h}+r x^{Q+hR},\qquad Q=q^i,\quad R=q^{m-i}.
$$

We first count the classes at fixed $m,k$ and then compare the two constructions where their dimension ranges intersect.

We adapt the [Sylow reduction of Göloğlu and Kölsch, §4](https://arxiv.org/pdf/2111.04197#page=10) to $m$ layers. First note that the image of $x\mapsto x^{Q+hR-1-h}$ on the multiplicative group is $U^D$. Indeed its exponent equals $(Q-1)(1-hR)$ modulo $M$. The first factor has gcd $q-1$ with $M$ since $\gcd(i,m)=1$. The second has gcd $D$ since multiplying by $Q$ reduces it to $Q-h$ and $\gcd(ik-s,mk)=m$. As $\gcd(D,q-1)=1$, the product has gcd $D(q-1)$ with $M$. It follows also that $r\mapsto r^{M/D}$ maps $U$ onto all $D$-th roots with kernel $U^D$.

Each primitive phase class contains a generator of $U$. Given any generator, the exponents giving that phase are a unit class modulo $D$. Combine that congruence with one modulo every other prime divisor of $|U|$ by the Chinese remainder theorem. The resulting exponent is prime to $|U|$. The original construction gives APN maps at generators. Input scaling by $c$ and division of the output by $c^{1+h}$ multiply the ratio by $c^{Q+hR-1-h}$, so the full range under consideration is APN.

## Test the linear equivalences over the subfield

Suppose first that the steps agree and that $F_{s,r}(Ax)=B(F_{s,r'}(x))$ up to affine summands, for invertible $\mathbb F_q$-linear maps $A,B$. Every exponent on both sides has two distinct bits since $s$ is nonzero modulo $k$. Consequently the affine summands disappear. Write $A(x)=\sum_u a_u x^{q^u}$ and similarly for $B$, with indices modulo $m$. In positions $q^u+hq^v$ the source coefficients on the left are

$$
C_{uv}=a_u a_v^h+r a_{u-i}^{Q}a_{v+i}^{hR}.
$$

These positions are all distinct since the two bits are in different residue classes modulo $k$. On the right only $v=u$ and $v=u-2i$ are possible. At $(u,u)$ the coefficient is $b_u$, and at $(u+i,u-i)$ it is $b_u(r')^{q^u}$.

For $m=3$ the forbidden positions $v=u-i$ give $a_u a_{u-i}^h=r a_{u-i}^Q a_u^{hR}$. Two nonzero coefficients therefore imply that $r$ is a seventh power in $K^\times$, since $h-Q$ and $1-hR$ are multiples of seven. This contradicts the phase condition. Every pair of indices has the indicated form in one order.

For $m=4$ all opposite-parity pairs are forbidden. If both parities occur in the support, pick a nonzero even and a nonzero odd index. Vanishing at both orders forces both neighbors of both indices to occur, hence all four. The forbidden equalities imply that $a_{u-i}^Q/a_u$ depends only on the parity of $u$, by fixing an opposite-parity $v$. Call these two ratios $c_0,c_1$. We have $A=A_0+A_1$ split into even and odd terms. Then $A_0(x)^Q=c_1 A_1(x)$, so $A$ factors through $A_0$ followed by a map $y\mapsto y+c_1^{-1} y^Q$. To obtain a contradiction one must check the second relation as well.

In fact the two relations yield $A_0(x)^{q^2}=c_1^Q c_0 A_0(x)$, as $Q^2$ acts as $q^2$ on $K$. Thus $A_0$ has image size at most $q^2$, impossible for invertible $A$. So only one parity occurs.

If two terms of one parity occur, write $A(x)=u_0(y+\lambda y^{q^2})$ with $y=x^{q^j}$. Absorb the output scaling and the Frobenius rotation into $B$ and the parameters. The new left parameter $r_0=r u_0^{Q+hR-1-h}$ has the same primitive phase, since $Q+hR-1-h$ is divisible by $D$. Compare the diagonal at $(-i,-i)$ and then the entry $(0,2i)$. The former gives $b_{-i}=r_0\lambda^Q$, while the latter gives

$$
\lambda^{h-Q}=r_0(r'_0)^R.
$$

Comparing the diagonal at zero and the entry $(i,-i)$ already gives $b_0=1$, $r'_0=r_0$, because only even positions occur. The left side is a fifteenth power, while $1+R$ is nonzero modulo fifteen. This contradicts primitivity of the phase.

Thus in either family $A(x)=a x^{q^j}$, forcing $B(x)=a^{1+h}x^{q^j}$ and

$$
(r')^{q^j}=r a^{Q+hR-1-h}.
$$

The exponent on $a$ has image $U^D$ as shown above. At a fixed $s$ the subfield-linear equivalences are therefore precisely Frobenius on phases, since powers of $q$ on $\mathbb F_{2^m}$ generate its entire Galois group. For a self-equivalence the primitive phase forces $j=0$, and the resulting group of subfield-linear pairs has size $D(q-1)$.

## Remove the subfield-linearity assumption

Take a primitive divisor $p$ of $2^k-1$ by Zsigmondy's theorem. The case $k=6$ is excluded under both sets of hypotheses. Then $\mathrm{ord}_p(2)=k$, $p>k$ and $p$ divides neither $D$ nor $1+h$ since $k\nmid m$ and $k\nmid 2s$. Let $P_s$ be the pairs of scalar multiplications by $(c,c^{1+h})$ for $c$ in the Sylow $p$ subgroup of $\mathbb F_q^\times$. These preserve the polar map. Work in the finite group of invertible binary linear pairs preserving that bilinear map, which is equivalent to preserving the quadratic map up to affine terms.

The centralizer of $P_s$ is exactly the group just computed. Indeed on each side any scalar of order $p$ generates $\mathbb F_q$ as a field. The normalizer modulo the centralizer has order dividing $k$, because conjugation on the input multiplier induces a field automorphism and the input projection of $P_s$ is faithful. Consequently $P_s$ is a Sylow subgroup of the full group. Otherwise it would be properly contained in its normalizer inside a larger finite $p$-subgroup, whereas the full normalizer has $p$-part exactly $|P_s|$.

Any EA equivalence induces an equivalence of polar maps, since translations of quadratic maps add affine terms. Conjugating by a self-equivalence of the target, arrange by Sylow conjugacy that the equivalence carries one $P_s$ onto the other. The two linear maps then normalize the algebra of $\mathbb F_q$ scalars and hence are semilinear over $\mathbb F_q$. Their Frobenius shifts may initially be different. The quadratic terms on the left now have bit separation $\pm s$ modulo $k$ and those on the right have separation $\pm s'$ modulo $k$, regardless of either shift. No side is zero, so $s'=\pm s\bmod k$.

## Count steps

Negating $s$ and raising the new output to $h$ gives the original support. Replacing $s$ by $s-2ik\bmod n$ changes $i$ to $-i$ since $k^2=1\bmod m$. Raising that output to $Q$ interchanges the two powers. These operations preserve the parameter range, allowing Frobenius and inversion on the coefficient. They connect all four admissible steps whose reductions modulo $k$ are $s$ or $-s$. Indeed there are two unit lifts per residue by the Chinese remainder theorem and the second operation exchanges those lifts. The four-layer exchange also occurs in [Davidova and Kaleyski, proof of Theorem 1](https://doi.org/10.1007/978-3-030-68869-1_11).

It remains to compare at the very same step. After the Sylow alignment, conjugation of the scalar pairs acts by the same field automorphism on the two sides, because $(c,c^{1+h})$ goes to $(c', (c')^{1+h})$ and either entry of order $p$ generates the subfield. Removing that common Frobenius shift changes a coefficient only by Frobenius and reduces to the subfield-linear argument. Hence the $D$-th roots of exact order $D$ give two Frobenius orbits at each fixed step. Indeed for $D=7$ the orbits on exponents are $\pm\{1,2,4\}$ and for $D=15$ they are $\pm\{1,2,4,8\}$. There are $\varphi(k)/2$ classes of step residues up to sign. This proves the count.

## Why the two families are disjoint

Let $n=12t$, with $k_3=4t$ and $k_4=3t$. The admissibility conditions are precisely $\gcd(t,6)=1$. Write $E$ for the exclude parity adjoint with respect to the absolute trace pairing. For EA-equivalent quadratic APN functions $G=V F W+H$, with $V,W$ invertible binary linear and $H$ affine, the defining plane counts give

$$
E(G)=V^{-T} E(F) W^{-T}.
$$

Here the superscript means the inverse transpose. Input translations can be absorbed into $H$. Consequently the first adjoints have the same APN status and equally many nonzero roots. If both chains stay APN then $E^{2j}(G)=V E^{2j}(F) W$ for every positive $j$, by applying the rule twice at a time. The least positive $j$ for which $E^{2j}(F)-F$ is affine is therefore an EA invariant. [Carlet and Thornburgh, arXiv:2608.23888v2, Definition 5.1 and Proposition 5.11](https://arxiv.org/html/2608.23888v2#S5)

Use the [three-layer adjoint formula](https://github.com/eb1386/mathproofs/tree/main/bcl-adjoint-dynamics) and the [four-layer adjoint formula](https://github.com/eb1386/mathproofs/tree/main/bcl-four-layer). In both families the first adjoint is either non-APN or starts a periodic APN chain. Each successive map has the original two quadratic exponents. Thus an affine difference of two iterates must vanish by uniqueness of the reduced polynomial. For a period $p$ the invariant just defined is $p/\gcd(p,2)$.

If both chains continue, the three-layer periods $1,2,3,6,14$ give invariant values in $\{1,3,7\}$. In four layers the phase multiplier $2k_4-1=6t-1$ modulo fifteen belongs to $\{2,5,8,11,14\}$. The cases that continue have period twelve or thirty, giving invariant values in $\{6,15\}$. The sets are disjoint. If exactly one chain stops, the APN status alone separates the two.

Finally suppose both first adjoints fail to be APN. In three layers this means $k_3=1\bmod7$. The new ratio has phase one since the old phase is raised to $k_3-1$. The new ratio is in $U^7$, which is the image of the exponent difference by the first calculation in this proof. Hence the first adjoint has exactly $7(2^{4t}-1)$ nonzero roots, obtained by raising the input to that difference and setting it equal to the inverse ratio. In four layers the only possible nonunit multiplier is five. It sends the primitive phase to an element of order three. The new ratio lies outside $U^{15}$ for the four-layer norm group. The four-layer first adjoint therefore has no nonzero root. The root counts differ even in this final case.

The two EA counts consequently add to $\varphi(4t)+\varphi(3t)=4\varphi(t)$, using coprimality. All maps here are quadratic APN. [Yoshiara’s Theorem 1](https://doi.org/10.1007/s10801-011-0309-1) gives the same distinctions and counts for CCZ equivalence.

## Verification

Run `python check.py` in this folder. The verifier checks all support masks in the two coefficient comparisons and both changes of step for the 4,520 three-layer and 4,012 four-layer parameter choices through $k=100$. It tests the exponent and scalar identities, without enumerating arbitrary coordinate changes.

The verifier also checks the adjoint comparison in all 70 admissible residue classes modulo 210. It prints these examples.

~~~text
dimension 12, classes = 2 + 2 = 4
dimension 60, classes = 8 + 8 = 16
dimension 1452, classes = 220 + 220 = 440
~~~

Run `lake build` in the repository root for the accompanying Lean lemmas. They check finite support restrictions, both small Frobenius orbit partitions, the obstruction in the two-term case and the residue comparison using the published period formulas. The Sylow argument, field calculation, adjoint formulas and deduction of the class count are written proofs. The full theorem has an exact check, not lean checked yet.
