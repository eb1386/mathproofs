STATUS: PROVED

# All specializations in Katz, Rojas-León and Tiep's Remark 31.8

In characteristic three take the rank-seven sheaf on the $`t`$-line with additive phase $`x^7+s x^5+t x`$ and quadratic multiplicative character in $`x`$. For every $`s\in\overline{\mathbb F}_3`$ its geometric monodromy group is given by the following cases.

- $`\mathrm{SU}_3(3)`$ if $`s=0`$.
- $`{}^2G_2(3)`$ if $`s^7=-1`$.
- $`\mathrm{Sp}_6(2)`$ for every other $`s`$.

Katz, Rojas-León and Tiep proved the three-way group classification, identified the fibers at $`0,-1,1`$, and established that only finitely many fibers could be exceptional. Scaling the variable in their known fiber at $`-1`$ already gives all seven Ree parameters. Their Remark 31.8 asks for the remaining fibers and a conceptual explanation of Theorem 31.6(d) at $`-1`$. The proof below excludes every additional exceptional parameter and derives the cubic quotient at $`-1`$ from an explicit symplectic isometry. [2025 memoir, DOI 10.1090/memo/1559](https://doi.org/10.1090/memo/1559) and [authors' text of Remark 31.8](https://web.math.princeton.edu/~nmk/krlt_spor_revision_v5.pdf#page=126).

**Verification of the full theorem: exact check, not lean checked yet.** The arguments about sheaves, local monodromy, characters and arithmetic descent are written here. The Lean file verifies five declarations covering the triple-phase formula, the parameter elimination, the polar numerator, the intertwining and determinant identities, and the Gaussian phase coboundary. The Python verifier checks exact finite-field consequences. [Python verifier](check.py) and [Lean source](Proof.lean).

## Reproduction

From the repository root, run

```text
python krlt-rank-seven-specializations/check.py
lake build
```

The standalone Python program uses only the standard library. It checks all third moments and exterior-square transforms at 39 coefficients over the fields of orders 3, 9 and 27. It also computes the exterior-square trace support for every coefficient over the field of order 729, where all seven Ree coefficients occur for the first time. The last check uses the trace of the original phase over the quadratic extension of order 531441 and Newton's identity. It finds seven coefficients with two nonzero Fourier periods each and 722 coefficients with none. A period $`b`$ is detected by $`\mathrm{Tr}(bt)=0`$ at every $`t`$ where the exterior-square trace is nonzero. Finite-field computations supply checks of the formulas used below.

## The source theorem

Write $`V_s`$ for Katz, Rojas-León and Tiep's rank-seven local system on the affine $`t`$-line in characteristic three, and $`K_s`$ for its geometric group. Their Theorem 31.6 and Remark 31.8 give the trichotomy $`\mathrm{Sp}_6(2)`$, $`\mathrm{SU}_3(3)`$ or $`R={}^2G_2(3)=\mathrm{SL}_2(8)\rtimes C_3`$, with $`K_0=\mathrm{SU}_3(3)`$ and $`K_{-1}=R`$. Their two-parameter arithmetic image is finite with the normalization below. [Primary theorem and question](https://web.math.princeton.edu/~nmk/krlt_spor_revision_v5.pdf#page=124)

## The third tensor moment

Fix a finite field $`k`$ containing $`s`$. Enlarge it so that the arithmetic and geometric images on the $`t`$-line coincide. This is possible because the original arithmetic image is finite. Over each extension $`L/k`$ write $`Q=|L|`$, $`\chi`$ for the quadratic character extended by zero, $`\psi`$ for the canonical nontrivial additive character, $`G=\sum_z\chi(z)\psi(z)`$ and

```math
T(t)=G^{-1}\sum_x\chi(x)\psi(x^7+s x^5+tx).
```

We may enlarge $`k`$ to contain $`\mathbb F_9`$, so the conjugate Gauss denominator agrees as well. The mean of $`T(t)^3`$ tends to the dimension of the $`K_s`$-invariants in $`V_s^{\otimes3}`$ by finite-cover equidistribution, or by the trace formula and Deligne's weight bound. That dimension is one for the unitary group in its seven-dimensional representation, as used in the proof of Theorem 31.6(d).

Orthogonality in $`t`$ restricts the ordered triple $`(x,y,z)`$ to $`x+y+z=0`$. Parametrize it uniquely as $`(X+a,X-a,X)`$. Its product is $`X^3-a^2X`$, and expansion in characteristic three gives the sum of the three phases without the linear term as

```math
(X^3-a^2X)\,a^2(a^2-s).
```

The $`a=0`$ contribution vanishes because $`\sum_X\chi(X^3)=0`$. For $`a\ne0`$ put $`X=au`$ and $`c=a^5(a^2-s)`$. The sum in $`u`$ is $`\chi(a)\sum_u\chi(u^3-u)\psi(c(u^3-u))`$. The map $`u\mapsto u^3-u`$ has kernel $`\mathbb F_3`$ and image the absolute-trace-zero hyperplane. Character orthogonality replaces this sum by $`\chi(a)G\sum_{h\in\mathbb F_3}\chi(c+h)`$, valid also when $`c+h=0`$. Consequently

```math
Q^{-1}\sum_{t\in L}T(t)^3=G^{-2}\sum_{h\in\mathbb F_3}\sum_{a\in L}\chi\big(a^6(a^2-s)+ha\big).
```

For $`h=\pm1`$ the polynomial has a simple zero at zero. For $`h=0`$ and $`s\ne0`$, its two roots with $`a^2=s`$ are simple over the algebraic closure. All three polynomials are therefore nonsquares when $`s\ne0`$, so the quadratic character sum bound is $`O(\sqrt Q)`$ with an absolute constant. Since $`|G|^2=Q`$, the mean tends to zero. Thus $`K_s`$ cannot be $`\mathrm{SU}_3(3)`$ unless $`s=0`$.

## The exterior square of the Ree group

Suppose $`K_s=R`$. Put $`J=\mathrm{SL}_2(8)`$. Its nontrivial irreducible representations have degree at least seven. The restriction of $`V_s`$ to $`J`$ is nontrivial, hence irreducible of degree seven. The four degree-seven characters are indexed by pairs $`\{\pm j\}`$ with $`j=1,2,3,4`$ on the nonsplit torus of order nine. Outer Frobenius permutes the indices by multiplication by two up to sign, fixing only $`j=3`$. Thus $`V_s|_J`$ has character $`D_3`$. [Ordinary character table of SL(2, 8)](https://www.math.rwth-aachen.de/homes/sam/ctbllib/ctbltoc/data/L2%288%29.html)

On the identity $`D_j`$ is seven; on nontrivial unipotents it is $`-1`$ and on nonidentity split semisimple elements it is zero. At a nonsplit element with eigenvalue $`\lambda`$ of order dividing nine, $`D_j=-(\lambda^j+\lambda^{-j})`$, identifying torus characters with complex ninth roots. The formula $`(D_3(g)^2-D_3(g^2))/2`$ gives

```math
\bigwedge^2 V_s\big|_J=D_1\oplus D_2\oplus D_4.
```

Both sides take values $`21,-3,0,3,0`$ at the identity, unipotents, split elements, nonsplit elements of order three and nonsplit elements of order nine, respectively. A generator of $`R/J`$ cycles the three summands. The exterior square is therefore induced from one of them. Tensoring it by a character of $`R/J`$ preserves its isomorphism class.

On the affine $`t`$-line the nontrivial quotient character gives an Artin–Schreier sheaf $`\mathcal L_{\psi(bt)}`$ with $`b\ne0`$. The upper breaks of the original family are at most $`7/6`$, so the same bound holds for the character of its geometric image. The pole order at infinity in Artin–Schreier reduced form is a positive integer, hence it is one. The primary authors use the same quotient-character argument in Corollary 31.7. After extending $`k`$ the character and exterior-square isomorphism hold arithmetically: take $`b\in k`$ and kill the finite constant-field quotient of the combined representation. [Slope and character argument in Corollary 31.7](https://web.math.princeton.edu/~nmk/krlt_spor_revision_v5.pdf#page=126)

## Fourier transform of the exterior square

The self-twist implies that on every finite extension of this $`k`$, multiplying the exterior-square trace by $`\psi(bt)`$ leaves it unchanged. Its additive Fourier transform in $`t`$ therefore has period $`b`$.

Up to a nonzero scalar depending only on $`L`$, its Fourier coefficient at $`u`$ is

```math
M_L(u)=\sum_{v\ne0}\chi(v)\psi\big(C(u)+B(u)v+A(u)v^2\big),
```

where $`C=u^7+s u^5`$, $`A=-u(u^2+s)`$ and $`B=-u^5+s u^3-u^{1/3}`$. Indeed the Euler product for the rank-one sheaf in $`x`$ equals the characteristic polynomial of Frobenius on its middle compactly supported cohomology, since its other cohomology vanishes. The degree-two coefficient is the exterior-square trace. Expanding the Euler product selects all monic quadratics with nonzero constant term, including irreducible quadratics and repeated roots. Write them as $`Y^2-uY+v`$. Their contribution is $`\chi(v)\psi(P_7+sP_5+tu)`$, where $`P_i`$ is the sum of the two roots each raised to the power $`i`$. The quadratic recursion gives

```math
P_5=u^5+u^3v-uv^2,\qquad P_7=u^7-u^5v-u^3v^2-uv^3.
```

Fourier transformation fixes $`u`$. Inside the additive character the term $`-uv^3`$ can be replaced by $`-u^{1/3}v`$. Constant Gauss normalization only rescales the exterior-square coefficient and preserves the period. [Euler-product coefficient method, Katz and Tiep §2.3](https://web.math.princeton.edu/~nmk/kt18final.pdf#page=36)

Since $`M_L(0)=\sum_{v\ne0}\chi(v)=0`$, periodicity forces $`M_L(b)=0`$ over every extension. This requires $`A(b)=B(b)=0`$. In fact, if $`A(b)\ne0`$ the twisted quadratic in $`v`$ has precisely two nonzero Frobenius eigenvalues on $`H_c^1(\mathbb G_m)`$. Its compactly supported Euler characteristic is $`-2`$ by the Swan conductor two at infinity and zero at the tame origin. The other cohomology groups vanish because the curve is nonproper and the sheaf geometrically nontrivial. The first and second power sums of two nonzero eigenvalues cannot both vanish. If $`A(b)=0`$ and $`B(b)\ne0`$, the coefficient is a nonzero quadratic Gauss sum. The constant factor $`\psi(C)`$ never vanishes.

Since $`b\ne0`$, the first equation gives $`s=-b^2`$. The second gives $`b^5=b^{1/3}`$, hence $`b^{14}=1`$ and $`s^7=-1`$. Conversely, for any seventh root of unity $`\xi`$, change variables $`x\mapsto\xi x`$ and rescale $`t`$. This changes $`s`$ into $`s\xi^5`$ and preserves its geometric group; any resulting multiplicative-character factor is geometrically constant. Since the fifth power permutes the seventh roots, the known case $`s=-1`$ gives $`K_s=R`$ for all seven values with $`s^7=-1`$. All other nonzero parameters have the remaining group $`\mathrm{Sp}_6(2)`$.

## A conceptual proof at minus one

At $`s=-1`$ we construct period one directly, using the Fourier coefficient $`M_L(u)`$ above. This derives the base case of the rescaling argument from the subgroup trichotomy. The order-three character appears on the original $`t`$-line.

## A quartic and its translation operators

For $`A\ne0`$ in characteristic three, consider the rank-three compactly supported middle cohomology of the additive character sheaf of

```math
f(w)=A w^4+B w^2.
```

Parity $`\Pi:w\mapsto-w`$ commutes with the family. Its fixed line is the middle cohomology of $`\psi(Av^2+Bv)`$, using $`v=w^2`$. The opposite eigenspace, of rank two, has the quadratic Kummer input $`\chi(v)`$. Both conclusions follow from the two summands of the pushforward by $`w\mapsto w^2`$.

The projective action on the rank-three space is controlled by a symplectic plane over $`\mathbb F_3`$. Write $`\alpha=-B^3/A^3`$, $`\delta=A^{-2}`$ and take

```math
W=\{x:x^9+\alpha x^3+\delta x=0\}.
```

The polynomial is separable and additive, so $`W`$ is a two-dimensional $`\mathbb F_3`$-space. For $`x\in W`$, put $`\kappa_x=Bx-Ax^3`$. Its cube equals $`Ax`$, and

```math
f(w+x)-f(w)-f(x)=(\kappa_x w)^3-\kappa_x w.
```

Translation by $`x`$ therefore induces a projective operator $`T_x`$ on cohomology. Trivializing the constant character sheaf at $`f(x)`$ affects only the scalar of a lift. Composition gives $`T_xT_y=T_{x+y}`$ in the projective group. The commutator of linear lifts is the fixed additive character of $`\kappa_x y-\kappa_y x=A(xy^3-yx^3)`$, up to a common inversion convention. This expression is in $`\mathbb F_3`$ since its cube equals itself. It is nonzero for independent $`x,y`$. Denote the resulting nondegenerate alternating form by $`\beta`$.

We explain why an isometry between these $`W`$ local systems determines a projective equivalence of the quartic cohomologies. At a geometric base point choose a symplectic basis of $`W`$. Scale its two translation lifts to have cube one. Their commutator is a primitive cube root, so the second operator cyclically permutes the three eigenlines of the first. This proves irreducibility and uniqueness up to isomorphism for the given central character. To identify the projective centralizer of the $`T_x`$, take any lift of a centralizing operator. Its commutation phases form a character of $`W`$. Nondegeneracy gives a unique translation $`T_y`$ with those phases, and dividing by that translation leaves a scalar by irreducibility. This is the two-dimensional case of the finite Heisenberg representation. [Heisenberg representation over finite fields](https://web.ma.utexas.edu/users/hadani/selfReducibility.pdf)

Identify the two projective translation actions via the given symplectic isometry and the preceding uniqueness. The two projective parity operators now implement the same inversion of $`W`$. Their ratio is a translation. Conjugating the identification by a translation aligns the parities, since multiplication by two is invertible on $`W`$. Among the normalizing projective operators commuting with this aligned parity, the action on $`W`$ is faithful, since a translation commuting with inversion has label zero. On each geometric loop the two monodromy actions preserve parity and act on the translation operators as prescribed by their $`W`$-actions. Consequently their projective monodromy representations agree. The original linear representations differ by a character, determined by their one-dimensional parity eigenspaces. In particular, if those lines agree after a prescribed scalar twist, their opposite rank-two eigenspaces agree after that same twist.

## An isometry over the parameter line

Now set

```math
A=u-u^3,\qquad B=-u^5-u^3-u^{1/3},\qquad C=u^7-u^5.
```

Let a prime denote evaluation at $`u+1`$. Work on the open set $`A\ne0`$, which is stable under this translation. Cube roots of the parameter can be taken on a purely inseparable cover without changing the geometric local systems. Here $`A'=A`$, $`\delta'=\delta`$. The isometry is given by

```math
x\longmapsto y=cx+ex^3,\qquad
c=-u^7-u^6-u^4+u^3+u-1,\qquad e=u^5+u^4+u^3-u^2+u.
```

To verify it, put $`P=1+A^2(1-u^2-Au-A^2)`$. Then $`\alpha=P/A^2`$. The required rational identities in characteristic three are

```math
c^9-c=\alpha^3e^9-\alpha'e^3,\qquad
\alpha'c^3-\alpha c=\delta^3 e^9-\delta e,\qquad
c^4-ce^3\alpha+e^4\delta=1.
```

They can be checked by clearing the denominators and expanding. Since $`x^9=-\alpha x^3-\delta x`$, the first two equalities give $`y^9+\alpha'y^3+\delta y=0`$. In coordinates $`(x,x^3)`$ and $`(y,y^3)`$ the two rows of the map are $`(c,e)`$ and $`(-e^3\delta,c^3-e^3\alpha)`$. Their determinant is the third identity. Since the alternating forms are $`A`$ times the coordinate determinant on both sides, the map is an isometry. All coefficients are defined over the parameter field, so it intertwines the geometric actions.

We compare the parity-fixed lines after the scalar twist $`\psi(C)`$. Completing the ordinary quadratic gives the character $`\chi(A)\psi(C-B^2/A)`$ times a common Gauss constant, because $`4=1`$ in characteristic three. Put $`v^3=u`$ and $`H=-v^6-v^4+v`$. Direct expansion gives

```math
\left(C'-\frac{B'^2}{A}\right)-\left(C-\frac{B^2}{A}\right)=H^3-H.
```

The required rank-one character sheaves therefore agree. The translation-operator argument makes the two twisted rank-two systems geometrically isomorphic on the open set. This calculation uses only the displayed polynomial identities and the quadratic Gauss formula. [Lean checks of the four identities](Proof.lean)

## Recovering the cubic quotient

The comparison holds for arithmetic Frobenius as well. Work over the perfect parameter cover $`u=v^3`$ over $`\mathbb F_3`$ and use the same additive character with values in $`\overline{\mathbb Q}_\ell`$ on both sides. For every arithmetic loop $`g`$, functoriality of pullback under translation gives $`gT_x g^{-1}=T_{gx}`$ projectively. Parity is defined over $`\mathbb F_3`$ and commutes with $`g`$. The polynomial isometry has coefficients in $`\mathbb F_3[v]`$ after denominators are inverted, so the aligned projective representations give the same action for this $`g`$ by the same centralizer argument. Their scalar ratio is a character. Projective equality of the two parity operators identifies their actual fixed lines because each involution has one eigenline of multiplicity one and a second eigenspace of dimension two. Consequently the scalar ratio can be read on those lines for every $`g`$. Their common quadratic Gauss factor is independent of $`u`$, $`A'=A`$, and the displayed Artin–Schreier coboundary is defined over the base itself. This proves arithmetic equality of the scalar-twisted rank-two traces on the open set, without an assumption about the arithmetic monodromy of the quartics. At $`u=0,1,-1`$, both $`A`$ and $`B`$ vanish, and the Fourier coefficient is zero on every extension. Thus the transform has period one over every extension.

By Fourier inversion, tensoring $`\bigwedge^2 V_{-1}`$ with $`\mathcal L_{\psi(t)}`$ preserves its trace on all those extensions. Chebotarev and finite monodromy give an isomorphism of the geometric representations. The nontrivial cubic Artin–Schreier character must therefore factor through $`K_{-1}`$: any geometric loop in the kernel of $`V_{-1}`$ acts identically on its exterior square, hence must have twisting character value one. The other possibilities $`\mathrm{Sp}_6(2)`$ and $`\mathrm{SU}_3(3)`$ are perfect. Only $`{}^2G_2(3)`$ has such a quotient. This proves the Ree specialization on the original $`t`$-line and supplies the sufficiency used in the all-parameter classification.

## Arithmetic groups over finite fields

Take the Gauss normalization of Theorem 31.6 and $`s\in\mathbb F_{3^j}`$. In even degree the arithmetic group is the geometric group for every $`s`$. In odd degree the answers are $`G_2(2)`$ at zero, $`C_2\times{}^2G_2(3)`$ at minus one and $`C_2\times\mathrm{Sp}_6(2)`$ everywhere else.

Indeed the determinant of the two-parameter family is geometrically trivial and equals $`(-1)^j`$ on Frobenius over an extension of degree $`j`$, as follows by restricting its constant determinant to minus one. The arithmetic group on a slice normalizes its geometric group inside the two-parameter arithmetic group. For the full symplectic geometric group, the ambient bound in Theorem 31.6(b) and this determinant give the answer. For the Ree geometric group, maximality of its proper nonnormal subgroup inclusion in $`\mathrm{Sp}_6(2)`$ makes it its own normalizer there. The determinant therefore gives the same direct central factor in odd degree. Since $`3`$ has order six modulo seven, the six Ree parameters other than $`-1`$ are defined only in even degree. Finally the unitary statement is Theorem 31.6(c) with its cyclic constant quotient of order two. In particular the conceptual argument also recovers the arithmetic assertion at $`s=-1`$ in part (d). [Theorem 31.6, including its determinant argument](https://personal.us.es/arojas/files/krlt_spor.pdf#page=122)
