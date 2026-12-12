STATUS: PROVED

# A symmetry test for quadratic APN maps

In twelve binary dimensions, if the graph of a quadratic almost perfect nonlinear map has an affine symmetry of order 65, the map belongs to one of just two Gold classes. In ten dimensions the corresponding order is 33. There are three classes, including the binomial discovered by Edel, Kyureghyan and Pott.

## Classification

Take $m\ge4$, $q=2^m$ and a quadratic almost perfect nonlinear (APN) map $F$ on a binary vector space $V$ of dimension $2m$. Its graph is the set of pairs $(x,F(x))$ in $V\times V$. An affine permutation of $V\times V$ of order $q+1$ preserves that graph if and only if $F$ is extended affine equivalent to one of the following.

* A Gold map $x\mapsto x^{1+2^s}$ with $\gcd(s,2m)=1$.
* Only for $m=5$, the map $x\mapsto x^3+c x^{36}$ with $c$ of order three in the field of 1,024 elements.

Thus there are $\varphi(2m)/2$ classes, with one extra class at $m=5$. The count holds for both extended affine (EA) and Carlet–Charpin–Zinoviev (CCZ) equivalence. The symmetry can also be detected on the polar form. An element of the specified order is required, and we make no claim under the weaker assumption that the order divides the group size.

Yoshiara already exhibited the order-33 scalar symmetry of the ten-bit example. Beierle and Leander tabulated the Gold examples with order 17 in dimension eight. Bellini studied prime-order self-equivalences in dimension ten. The theorem here gives a single criterion in all dimensions $2m\ge8$. [Yoshiara, Proposition 5.1 and Note added in proof](https://msp.org/iig/2008/8-1/iig-v8-n1-p08-s.pdf#page=18) · [Beierle and Leander, arXiv:2009.07204, §4](https://arxiv.org/pdf/2009.07204#page=13) · [Bellini, arXiv:2611.18358, Table V](https://arxiv.org/abs/2611.18358)

## Why the ten-bit binomial is exceptional

In dimension ten the second exponent is 36 and exactly 62 nonzero coefficients work. Change the second exponent to 68 in dimension twelve and every coefficient fails. The exclusion holds in every larger even dimension with the corresponding exponent $2^m+4$.

Let $c\in\mathbb F_{q^2}^\times$. Consider

$$F_c(x)=x^3+c x^{q+4}.$$

The function is APN if and only if $m=5$ and the image of $c$ in $\mathbb F_{q^2}^\times/\mathbb F_q^\times$ has order three. Here APN means that $F_c(x+v)+F_c(x)=b$ has at most two solutions for every $v\ne0$ and every $b$.

## Where this case comes from

Yves Edel, Gohar Kyureghyan and Alexander Pott proved the full ten-bit criterion for $x^3+c x^{36}$, including the count of 62 coefficients. Jürgen Bierbrauer studied the varying exponent $2^m+4$ for odd $m$ with an order-three coefficient. His argument uses a genus-three curve and a further trace test. He conjectured a general list of crooked binomials. The result here classifies this particular support for every nonzero coefficient, and gives a two-sided bound for the number of admissible slopes. The general conjecture remains open here.

[Original example, arXiv:math/0506420, §4, Theorem 2](https://arxiv.org/pdf/math/0506420#page=6) · [Bierbrauer, Theorem 2 and §3](https://doi.org/10.1007/s10623-008-9227-1) · [Charpin and Kyureghyan, Example 6](https://www.rocq.inria.fr/secret/Pascale.Charpin/ijicot-16.pdf#page=13) · [Budaghyan, Helleseth and Kaleyski’s four-term extension](https://bora.uib.no/bora-xmlui/bitstream/handle/11250/2756784/quadrinomials_final_revision.pdf?sequence=1)

## Counting the failures

Let $N_c$ count elements $y$ with both $y^2+y$ and $y^4+y^q$ nonzero and with their ratio in $c\mathbb F_q^\times$. Put $h=2^{\gcd(m-2,4)}$. Outside the base field,

$$
|N_c-(q-h)|\le12\sqrt q,\qquad N_c\equiv0\pmod6.
$$

For $c\in\mathbb F_q^\times$, the count is $4q-h$ for even $m$ and $4q-h-4$ for odd $m$. At least $(q+1)\lceil N_c/14\rceil$ directions violate the APN bound. For instance, at $q=256$ this guarantees at least 1,285 bad directions for every coefficient.

## Proof of the collision estimate

Let $m\ge4$, $q=2^m$, $K=\mathbb F_{q^2}$, $c\in K^\times$ and $F_c(x)=x^3+c x^{q+4}$. Write $[c]=c\mathbb F_q^\times$. We count slopes for each of the $q+1$ such classes. A direction always means a nonzero element of $K$.

### Slopes and directions

Put $P(y)=y^2+y$, $Q(y)=y^4+y^q$. A slope $y$ is admissible for $[c]$ if $P(y)Q(y)\ne0$ and $P(y)/Q(y)\in[c]$. Denote their number by $N_c$. The polar derivative in direction $v$ satisfies

$$
F_c(vy+v)+F_c(vy)+F_c(v)
=v^3\big(P(y)+c v^{q+1}Q(y)\big).
$$

The right side is binary linear in $y$ and vanishes at zero and one. Thus every derivative equation has at most two solutions precisely when there are no further kernel elements for any $v$. For $y\ne0,1$ we have $P(y)\ne0$. The norm $v\mapsto v^{q+1}$ is onto $\mathbb F_q^\times$ with fibers of size $q+1$. It follows that $F_c$ is APN exactly when $N_c=0$, and each admissible slope supplies $q+1$ directions with a collision. This is the norm case of [Bierbrauer’s Theorem 2](https://doi.org/10.1007/s10623-008-9227-1).

Write $D_c$ for the number of directions where a derivative has a fiber of size greater than two. For fixed $r=c v^{q+1}$ the kernel satisfies $y^q=T_t(y)$ with $t=r^{-1}$ and $T_t(y)=y^4+t(y^2+y)$. Applying the $q$-th power gives $y=T_{t^q}(T_t(y))$. Subtracting $y$ gives a monic polynomial of degree sixteen, so at most fourteen nontrivial slopes have the same $r$. Each $r\in[c]$ comes from $q+1$ directions. We obtain

$$
D_c\ \ge\ (q+1)\left\lceil N_c/14\right\rceil.
$$

### The plane curve over the base field

Choose $\theta\in K\setminus\mathbb F_q$. Set $X=u+\theta v$ and $Y=u+\theta^q v$. These are independent coordinates over $K$, since $\theta\ne\theta^q$. On the $\mathbb F_q$-rational affine plane, $(X,Y)=(y,y^q)$ for exactly one pair $(u,v)$ for each $y\in K$. Let

$$
A=(X^2+X)(Y^4+X),\qquad B=(Y^2+Y)(X^4+Y).
$$

The equation $c^q A+c B=0$ in $u,v$ has coefficients in $\mathbb F_q$ because coefficient conjugation exchanges $X,Y$ and $c,c^q$. Substitution gives $c^q P(y)Q(y)^q+cP(y)^qQ(y)=0$. Where $P Q\ne0$ this says exactly that $P(y)/(cQ(y))$ is fixed by the $q$-th power map.

Every $Q$-zero lies on this curve. Both zeros of $P$ are already zeros of $Q$. The total to discard is

$$
h=\left|\lbrace y\in K:y^4=y^q\rbrace\right|=2^{\gcd(m-2,2m)}=2^{\gcd(m-2,4)}.
$$

Indeed the fixed field after applying inverse fourth powering is the fixed field of the $(m-2)$-fold binary Frobenius.

### The base coefficient class

If $c\in\mathbb F_q^\times$, put $s=X+Y$ and $p=XY$. Expanding in characteristic two yields

$$A+B=(s^2+s)(p+1)(p+s).$$

On the base plane this is the union of the two trace lines $\mathrm{Tr}(y)=0,1$ and the two norm loci $\mathrm{N}(y)=1$, $\mathrm{N}(y+1)=1$, where trace and norm are from $K$ to $\mathbb F_q$. Each line has $q$ points and each norm locus has $q+1$. The trace-zero line is the base field and meets them at $1$ and $0$ respectively. The trace-one line and the two norm loci meet pairwise only where all three meet, since $\mathrm{N}(y+1)=\mathrm{N}(y)+s+1$. Their common points are precisely the two roots of $y^2+y+1=0$ when $m$ is odd, and none when $m$ is even. In fact conjugation swaps these roots for odd $m$ and fixes both for even $m$. For each common point subtract two duplicate counts. Hence

$$
N_c=4q-h-4\mathbf 1_{\{m\ {\rm odd}\}}.
$$

### The other coefficient classes

Assume $r=c/c^q\ne1$ and let $\alpha^2=r$. We study the projective closure over an algebraic closure using the $X,Y$ coordinates. Its equation is the homogenization of $A+rB$,

$$
X^2Y^4+rY^2X^4+(XY^4+rYX^4)Z+(X^3+rY^3)Z^3+(X^2+rY^2)Z^4=0.
$$

The affine partial derivatives are $Y^4+X^2$ and $r(X^4+Y^2)$. Their common zeros satisfy $X=Y^2$, $Y=X^2$, hence $X\in\mathbb F_4$. If $X\notin\mathbb F_2$, substitution gives $1+r\ne0$. Thus the only affine singularities are $(0,0)$ and $(1,1)$. Translation by $(1,1)$ preserves the equation.

At the origin the initial form is $(X+\alpha Y)^2$. On $X=\alpha Y$ the cubic coefficient is $r(\alpha+1)\ne0$. In the blowup chart $X=Y(\alpha+t)$ divide by $Y^2$. The strict transform meets the exceptional line only at $t=0$, and the coefficient of $Y$ there is $r(\alpha+1)$. So the transform is smooth there, with a single point above the singularity. The same holds at $(1,1)$.

At infinity there are exactly three points. At $[1:0:0]$ the lowest term in coordinates $(Y,Z)$ is $rY(Y+Z)$. At $[0:1:0]$ it is $X(X+Z)$. These are ordinary nodes with two distinct tangents and each resolves after one blowup. The third point $[1:\alpha:0]$ is smooth since the partial derivative in $Z$ is $r^2+r\alpha\ne0$.

The singular locus is finite, so no geometric component is repeated. If the sextic decomposed, a factor of degree $d$ and its complement would have intersection number $d(6-d)\ge5$ by Bézout. Distinct components can meet only at singularities, and the two affine singularities each have only one branch. Each node allows at most one intersection of multiplicity one because the branches meet transversely. This contradiction proves geometric irreducibility. The arithmetic genus is ten. Each of the four double points lowers the genus by one upon blowing up, and no other singularities remain. The smooth projective model consequently has genus six. [Perrin, Algebraic Geometry, Chapter IX, Theorem 5.9 and §5.15](https://www.math.ens.psl.eu/~benoist/refs/Perrin.pdf#page=175)

### Rational points and the bound

The rational structure in these coordinates acts by $[X:Y:Z]\mapsto[Y^q:X^q:Z^q]$. It fixes both affine singularities and their unique preimages. It interchanges the nodes at infinity, so no point over either node is rational. As $\alpha^q=\alpha^{-1}$, the third point at infinity is rational. Therefore on the smooth projective model $C_c$ we have exactly

$$
\left|C_c(\mathbb F_q)\right|=N_c+h+1.
$$

The [Hasse–Weil bound](https://terrytao.wordpress.com/2014/05/02/the-bombieri-stepanov-proof-of-the-hasse-weil-bound/) gives

$$
\left|N_c-(q-h)\right|\le12\sqrt q.
$$

Also $6\mid N_c$. The transformations $y\mapsto y+1$ and $y\mapsto 1/y$ preserve admissibility. The first fixes the ratio and the second multiplies it by $y^{q+1}$. They generate the six fractional linear transformations permuting $0,1,\infty$. Their nontrivial involutions have no other fixed points and the order-three transformations fix only the two roots of $y^2+y+1=0$. At these roots $Q=0$ for even $m$ and $P/Q=1$ for odd $m$. Neither possibility contributes to a nonbase class, so every orbit counted here has size six.

Since $h\le16$, for $q\ge256$ we have $q-h-12\sqrt q\ge48$ by monotonicity. At $q=256$ the actual $h=4$ gives at least 60 slopes, hence at least 1,285 bad directions. The formula for the base class is positive throughout. This finishes the exclusion for $m\ge8$.

### The remaining finite fields

For each $m$ from four through seven, the verifier tries every $r\in K^\times$. It computes the nullity of the map $y\mapsto P(y)+rQ(y)$ by binary elimination on a polynomial basis. The map $r\mapsto r^{q-1}$ has kernel $\mathbb F_q^\times$, so its output labels precisely the coefficient classes. A class works if and only if every normalized derivative in it has kernel size two. Independently the verifier computes $P(y)/Q(y)$ for all admissible field elements and checks for each individual $r$ that its preimage size is exactly the kernel size minus two. It checks the sum $q^2-h$ over all classes.

The binary field modulus is chosen by excluding every nonconstant gcd with $X^{2^j}+X$ for $1\le j\le m$. A reducible polynomial of degree $2m$ would have an irreducible factor of some such degree and fail this test. The inverse table is verified by multiplication. The exact search gives no surviving class at $m=4,6,7$. At $m=5$ it finds exactly two, both with nonidentity tags whose cube is one. This characterizes both because the quotient is cyclic of order 33. Dimension ten therefore has precisely $2(32-1)=62$ working nonzero coefficients. This is the known example. Dimension six is included in the verifier only as a control, and dimension sixteen checks the first case of the analytic estimate.

## Classifying quadratic maps with a symmetry of order $q+1$

Let $V$ be a binary vector space of dimension $n=2m$ with $m\ge4$. For any quadratic APN function $F:V\to V$, put

$$B_F(x,y)=F(x+y)+F(x)+F(y)+F(0).$$

A polar automorphism is a pair $(A,C)$ of invertible binary linear maps satisfying $B_F(Ax,Ay)=C B_F(x,y)$. Extended affine (EA) equivalence means invertible affine changes of input and output and addition of an affine function. These operations act on the polar form by the linear parts of the coordinate changes. Thus they preserve the existence of a pair of any given order by conjugation.

**Claim.** A polar automorphism of order $q+1$ exists exactly for the Gold classes and, only if $m=5$, the class above of Edel, Kyureghyan and Pott. Equivalently one can require an element of order divisible by $q+1$. Divisibility of the group cardinality alone is not the hypothesis.

This is equivalent to the existence of an affine permutation of $V\times V$ of order $q+1$ preserving the graph of $F$. Indeed, [Kaspers and Zhou, Lemma 2.2](https://arxiv.org/pdf/2002.00673#page=6) identifies the graph stabilizer of a quadratic APN map with its EA stabilizer. Each element therefore has the form

$$
(x,z)\longmapsto(Ax+a,Cz+Lx+b).
$$

Projection to $(A,C)$ is a homomorphism to the polar automorphism group. Polarization removes the translations and the linear summand. The kernel is contained in the group of transformations $(x,z)\mapsto(x+a,z+Lx+b)$, a group of order a power of two. Thus an element of odd order $q+1$ keeps its order under projection. Conversely for any polar pair $(A,C)$ the function $F(Ax)+C F(x)$ is affine, say $Lx+b$, so the displayed transformation with $a=0$ is a lift preserving the graph. The lift has order a multiple of the order of the pair. Taking an appropriate power gives the required graph symmetry.

### Faithfulness and reduction to scalars

The polar values span $V$ by [Yoshiara, Lemma 5](https://doi.org/10.1007/s10801-011-0309-1). Here is a direct proof in our range. Indeed, each $B_F(v,\cdot)$ for $v\ne0$ has kernel $\{0,v\}$, so a proper span $W$ would have dimension $n-1$ and each such map would be onto $W$. After subtracting an affine function we could take $F$ valued in $W$, because its projection onto $V/W$ has zero polar form and hence is affine. A linear section lifts that projection.

For each nonzero linear functional $\lambda$ on $W$ put $S_\lambda=\sum_x(-1)^{\lambda(F(x))}$. Squaring the sum and grouping pairs by their difference gives $S_\lambda^2=2^n$. Every nonzero difference contributes zero by surjectivity onto $W$. Hence $S_\lambda=\pm2^m$. Character orthogonality gives

$$
2^{n-1}\left|F^{-1}(0)\right|=2^n+\sum_{\lambda\ne0}S_\lambda.
$$

The sum has an odd number of terms, so the right side has exact 2-adic valuation $m<n-1$. This contradiction proves the span assertion. In particular $C$ is determined by $A$, so the order of the pair equals the order of $A$.

Take a pair of order $q+1$, using a power if necessary. By [Zsigmondy’s theorem](https://research-repository.uwa.edu.au/files/21535004/Glasby_et_al_2017_PRIMITIVE_PRIME_DIVISORS_AND_THE_nTH_CYCLOTOMIC_POLYNOMIAL.pdf#page=2) choose a prime $p$ with $\mathrm{ord}_p(2)=2m$. The exceptional exponent six is excluded. We have $p\mid q+1$ because $2^m$ has order two modulo $p$. The map $A$ is semisimple since its order is odd. An eigenvalue of order divisible by $p$ has degree at least $2m$ over the binary field. Such an eigenvalue must occur because the order of a diagonalizable matrix is the lcm of its eigenvalue orders. Thus $A$ acts, in suitable field coordinates, as multiplication by some $\omega\in K$ of order $q+1$.

In field coordinates every binary quadratic map differs by an affine function from a sum of $x^{2^i+2^j}$ with $0\le i<j<n$. Indeed binary linear forms are sums of Frobenius powers, by dimension and uniqueness of the reduced polynomial. Products of such forms give all quadratic monomials in binary coordinates. Repeated positions give linear terms, and the distinct two-bit exponents are all below $2^n-1$.

If $p$ did not divide the order of $C$, the power $(q+1)/p$ of our pair would have input multiplier $\eta$ of order $p$ and trivial output. The difference $F(\eta x)+F(x)$ would then have zero polar form, hence be affine. Every quadratic exponent present must therefore satisfy $p\mid 2^i+2^j$. This forces $j-i=m$. Such a sum has the form $L(x^{q+1})$ up to affine terms with $L$ binary linear. Its polar kernel in direction one contains all of $\mathbb F_q$, contradicting APN. Thus $p$ divides the order of $C$ as well. The same eigenvalue argument allows independent output coordinates in which $C$ acts by multiplication by $\beta\in K^\times$.

Now $F(\omega x)+\beta F(x)$ is affine. All two-bit exponents present have the same residue modulo $q+1$, since each power $\omega^{2^i+2^j}$ must equal $\beta$. The common residue is nonzero.

### Why the support has at most two terms

Positions are read modulo $2m$. Distinct edges with the same nonzero residue cannot share a position because the order of two modulo $q+1$ is $2m$, as witnessed by $p$. No edge can be antipodal. Fold each position modulo $m$ with a minus sign for the upper lift, using $2^m\equiv-1\bmod(q+1)$. If four different folded positions occurred, the resulting signed sum could not vanish. Its absolute value is at most $q-1$, and the largest power exceeds the sum of the other three.

A matched folded position must therefore occur on opposite edges, with opposite lifts. Rotate so those two lifts are $0$ and $m$. After moving their contribution to the same side and dividing by two modulo the odd modulus, we have

$$1+a\equiv b\pmod{q+1}.$$

Here $a,b$ are signed powers of two of absolute value at most $q/4$, since the remaining folded positions are nonzero. This is equality of integers by the bound on the difference. One of $a,b$ is odd and thus equals $1$ or $-1$. Neither is zero. The only possibilities are $(1,2)$ and $(-2,-1)$. The first gives the edges $\{0,1\}$ and $\{m,2\}$. Rotating the second by $m$ and swapping the edges gives the same pair.

Every such pair has cyclic distances $1$ and $m-2$, which differ. A third edge would have to have distance different from both while making another pair of these same two distances. Therefore only a single edge or this pair is possible.

### Existence and exact counts

A single edge reduces by output Frobenius and scaling to a Gold map $x^{1+2^s}$. Its polar kernel in coordinates $x=vy$ is determined by $y^{2^s}+y=0$, so it is APN exactly when $\gcd(s,n)=1$. Two edges normalize to $x^3+c x^{q+4}$. The slope theorem restricts these to $m=5$ and the two order-three classes. Those classes are interchanged by Frobenius squaring of the coefficient, achieved by inverse squaring on the input and squaring on the output. Within each class all ratios are related by input and output scaling by the norm calculation. This gives just one EA class of binomials with both edges present.

Conversely, multiplication by $\omega$ supplies the input symmetry for every listed map. The output multipliers are $\omega^{1+2^s}$ and $\omega^3$ respectively. Their orders are $q+1$ for even $m$ and $(q+1)/3$ for odd $m$. Indeed a common divisor of $1+2^s$ and $q+1$ divides $2^{\gcd(2s,2m)}-1=3$, and three occurs exactly for odd $m$. The two-term case has $m=5$.

The Gold equivalence criterion is known [from Kaspers and Zhou, Theorem 4.1](https://arxiv.org/pdf/2002.00673#page=8). We give a direct distinction argument that also treats the two-term case. If a function $H$ is EA equivalent to a Gold map, then up to affine terms

$$A(x)^{1+2^s}=C(H(x))$$

for invertible binary linear $A,C$. Input translations on a quadratic map contribute only affine terms. Write $A(x)=\sum_i a_i x^{2^i}$. The coefficient on edge $\{i,j\}$ at left is the determinant of the two rows $(a_i,a_{i-s}^{2^s})$ and $(a_j,a_{j-s}^{2^s})$, using cyclic indices. The two-column Plücker relation implies that two disjoint nonzero edges require a second matching of nonzero edges on the same four vertices. Equivalently the product of the two indicated determinants equals the difference of the two alternate products, with an appropriate ordering.

For $H=x^{1+2^t}$ with $\gcd(t,n)=1$, the right side has one edge $\{i,i+t\}$ per nonzero coefficient of $C$. They lie in a cycle of length $n\ge8$, which has no four-cycle and hence no two alternate matchings. All edges must intersect pairwise, leaving at most two adjacent edges. Two adjacent edges would make $C$ a binomial of Frobenius shifts differing by $t$. This is singular because $\gcd(2^t-1,2^n-1)=1$ makes its nonzero root equation solvable. Thus there is just one edge. Every row outside its two positions must vanish since it has zero determinants against two independent rows. A nonzero $a_i$ makes rows $i$ and $i+s$ nonzero, so $s=\pm t\bmod n$. Conversely negating the step is achieved by output Frobenius.

For $H=x^3+c x^{36}$ in dimension ten, every nonzero coefficient of $C$ at index $i$ contributes the two disjoint edges $\{i,i+1\}$ and $\{i+2,i+5\}$. All such edges are distinct as $i$ varies, since their distances are one and three and neither is antipodal. One alternate matching requires an edge of distance five and the other an edge of distance two. Neither occurs. This rules out Gold equivalence, consistent with [Edel, Kyureghyan and Pott, Table 2](https://arxiv.org/pdf/math/0506420#page=7).

Consequently the count is $\varphi(2m)/2$ plus one when $m=5$. By [Yoshiara’s Theorem 1](https://doi.org/10.1007/s10801-011-0309-1) the same count holds for CCZ equivalence among these quadratic APN maps.

## Verification

Run `python check.py` in this directory. It uses only the standard library. The script enumerates all normalized derivatives via binary ranks and independently compares the exact slope multiplicities for $m=3,\ldots,8$. The ten-bit case has two working classes of 31 coefficients each. The first analytic case has 257 classes and no survivor. The script also regroups every two-bit exponent by its residue modulo $q+1$ through $m=100$. It prints class counts from the proved formula. It does not enumerate affine transformations.

Run `lake build` in the repository root. Lean checks the polar identity, the collision implication, the iterate equation, the subfield factorization, the tangent substitution, the signed congruence reduction and the implication for minors. The seven axiom reports use only propext, Classical.choice and Quot.sound or a subset. The geometry, point counts, finite enumeration and full equivalence argument are not Lean checked yet.
