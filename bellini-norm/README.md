STATUS: PROVED

# The norm projections of ten-bit triplicate APN functions

Choose five independent binary components of a quadratic APN function on ten bits, invariant under the nonzero scalars of $\mathbb F_4$. Suppose that in some $\mathbb F_4$-linear coordinates they give the field norm $x^{33}$ from $\mathbb F_{1024}$ to $\mathbb F_{32}$, up to a binary output basis. Exactly **two** extended affine classes occur. For a primitive $g$ they have representatives

$$x\longmapsto (x^{33},\operatorname{Tr}_{1024/32}(g x^e)),\qquad e=3,9.$$

With the norm projection fixed there are 1,408 distinct ten-dimensional binary component spaces, in four orbits under field scalings and Frobenius. Each representative contains 32 norm projections. One meets all others only at zero. The other 31 are the points of a copy of $\mathrm{PG}(4,2)$, with triples sharing a nonzero component as its 155 lines.

The projection hypothesis has an intrinsic test. Some binary five-space of Hermitian component matrices must admit a common nonscalar $\mathbb F_4$-linear self-adjoint operator. The recognition theorem extends to odd prime Hermitian dimension. For the two-output trace construction the proof also counts projections for every odd Hermitian dimension at least five.

**Scope.** This is a classification under a specified hypothesis. [Emanuele Bellini, arXiv 2611.18358, Conjecture 19](https://arxiv.org/html/2611.18358v1#S7) asks for the classification of **all** ten-bit quadratic canonical triplicate APN functions. The unrestricted conjecture remains open. The two functions here are known. The result determines exactly what the projection hypothesis forces.

## Verification

Run `python check.py` in this folder using Python 3.10 or later. It uses only the standard library. It finds 143,902 possible masks in 47 orbits. The search finds six rooted spaces, with orbit sizes after deduplication of 22, 682, 682 and 22. Two exact linear transformations and the rank-four plane counts 0 and 31 distinguish the two outcomes. A second enumeration inside both representatives recovers all 32 projections and checks the formula and the incidence structure.

Run `lake build` at the repository root. Twelve Lean axiom reports cover supporting results about nullities, small ranks, line counts, field degrees and group orders. The classification uses the written proof and exact computation. The full theorem is not lean checked yet.

## Proof

### From the symmetry to Hermitian forms

Let $E=\mathbb F_4$, let $\omega$ generate its multiplicative group, and first allow any odd prime $p$. Consider a binary quadratic APN map on $E^p$ with $2p$ binary outputs and $F(\omega x)=F(x)$, normalized by $F(0)=0$. APN means that each nonzero input difference gives each output difference at most twice. A binary component is a linear functional applied to the output.

The components have unique expressions $x^* H x$ for Hermitian $p$ by $p$ matrices $H$ over $E$, where the star denotes conjugate transpose. Indeed, their polar forms are $\operatorname{Tr}_{E/2}(x^*Hy)$. Varying $y$ by scalars recovers the $E$-valued pairing, so the diagonal map is injective. The $p^2$ binary parameters of a Hermitian matrix account for all invariant components. To see the upper bound, identify the input with $\mathbb F_{2^{2p}}$. A binary linear coordinate is a linearized polynomial. Multiplying at most two such coordinates and using $x^{2^{2p}}=x$ leaves only exponents of binary weight at most two. The reduced polynomial is unique. Scalar invariance keeps only exponents divisible by three, so the two bits must be in opposite parity positions. The constant is zero. On each doubling orbit of exponents the coefficients must be successive squares, since the value is binary. An orbit of length $d$ therefore contributes at most $d$ binary parameters. There are $p^2$ exponents in total.

We include the numerical argument behind the rank bound used below. See also [Budaghyan, Ivković and Kaleyski, Theorems 1 and 2](https://doi.org/10.1007/s12095-022-00587-2) and [Bellini, Proposition 18 and the following rank argument](https://arxiv.org/html/2611.18358v1#S7.SS1). For each $x\ne0$, the vectorial polar in direction $x$ has binary kernel $\{0,x\}$ by APN. Its image has a unique nonzero annihilating mask. In Hermitian coordinates this means that exactly one nonzero mask has $Hx=0$.

Write $h$ for the Hermitian nullity attached to a mask and sum over all $M=4^p-1$ nonzero masks. Counting nonzero radical elements gives $\sum(4^h-1)=M$. Also $F(x)\ne0$ away from zero. Otherwise the two pairs $\{0,x\}$ and $\{\omega x,\omega^2 x\}$ would both give difference zero in direction $x$. Thus the sum over nonzero masks of their character sums at frequency zero is zero by orthogonality. A Hermitian form diagonalizes into $p-h$ unit entries and $h$ zeros by splitting off vectors of nonzero diagonal value. Each unit contributes $1-3=-2$ and each zero contributes $4$. The sum for a mask is $(-2)^p(-2)^h$, so $\sum(-2)^h=0$. Consequently

$$\sum \big(4^h+(-2)^h-2\big)=0.$$

Every term is nonnegative and each term for $h\ge2$ is positive. Thus every nonzero mask has rank at least $p-1$. In particular the component space $V$ has dimension $2p$.

### Recognizing a norm projection

Suppose a binary $p$-space $D\subset V$ admits a nonscalar $E$-linear operator $T$ with $HT=T^*H$ for all $H\in D$. The same identity holds for every member of $R=\mathbb F_2[T]$.

If $R$ is not a field, its finiteness supplies two nonzero elements with product zero. Their ranks sum to at most $p$. Take the smaller-rank factor $S$, of rank $r\le(p-1)/2$. The Hermitian forms $HS$ descend to the quotient by $\ker S$, with their ranks unchanged. For $r=1$ there are at most two images. The kernel consists of forms killing $\operatorname{im} S$ and thus has size at most two. This would give $2^p\le4$. For $r\ge2$ the map is injective since no nonzero form kills an $r$-space. Product ranks are at least $r-1$. By [Schmidt's additive Hermitian bound, Theorem 1](https://arxiv.org/pdf/1702.02793#page=2), the image has size at most $2^{2r}<2^p$. For $p=5$ this only needs the elementary count of 16 binary Hermitian matrices of order two.

Thus $R$ is a field. If its binary degree is even, the quadratic subfield generator splits the input into its two eigenspaces for $\omega,\omega^2$. Balancing forces each eigenspace to be totally isotropic for every form because the eigenvalue and its conjugate differ. The only blocks are a rectangular matrix and its adjoint, so each nonzero form has even rank $p-1$. The dimensions must be $(p-1)/2,(p+1)/2$. The radical of each form is a line in the larger summand, and these lines are distinct. There are only $(2^{p+1}-1)/3<2^p-1$ such lines, a contradiction.

For odd degree $m>1$, the commuting fields generate $E\otimes_{\mathbb F_2}R$, a field by coprimality. Its action is faithful since it is unital. Hence $m$ divides $p$ and equals $p$. Set $L=\mathbb F_{2^p}$, $K=\mathbb F_{2^{2p}}$, and identify the input $E$-linearly with the one-dimensional $K$-space $K$. Balancing by $L$ and conjugate linearity on $E$ give $H(cx,y)=H(x,c^{2^p}y)$ for any $c\in K$. The trace pairing applied to $H(1,y)$ now gives

$$H(x,y)=\operatorname{Tr}_{K/E}(a x^{2^p} y),\qquad a\in L.$$

Indeed Hermitian symmetry forces $a^{2^p}=a$ by trace nondegeneracy. Conversely all such $a$ work. Their number is $2^p$, so these are exactly the forms in $D$. Their diagonals are $\operatorname{Tr}_{L/2}(a x^{2^p+1})$ because the fourth-power Frobenius runs through every automorphism of $L$. Conversely, every multiplication by an element of $L$ is a common adjoint. There are no others. Self-adjointness for $H_1$ and $H_a=H_1 M_a$ forces any common adjoint to commute with every multiplication $M_a$ from $L$, hence with $K$. It is multiplication by some $c\in K$ and $H_1$ forces $c^{2^p}=c$.

### Fixing the projection in ten bits

From now on $p=5$. Write $g$ for the residue of $X$ modulo $X^{10}+X^3+1$. The verifier checks its 1,023 distinct nonzero powers, certifying a field and primitive element. Let $N(x)=x^{33}$. Fix the five components of $N$. The remaining exponents form two binary doubling orbits of length ten represented by $3,9$. The norm orbit has length five. The coefficient description above identifies the quotient by the norm components with all pairs

$$ (a,b)\in K^2,\qquad x\mapsto\operatorname{Tr}_{K/2}(a x^3 + b x^9). $$

Any ten-space containing the norm components is the full preimage of a unique binary five-space $U$ of pairs. In the verifier a field element has polynomial-basis bits in increasing degree, and a pair has integer code $a+1024b$.

The norm polar in nonzero direction $x$ is $x^{32}y+xy^{32}$, with kernel $Lx$. Thus the full map is APN exactly when its other five outputs restrict to APN maps on all 33 such lines. This is the quadratic instance of [Carlet's bivariate criterion](https://doi.org/10.1007/s10623-010-9468-7). Invariance under $\omega$ groups the lines into triples, so $g^iL$ for $0\le i<11$ suffice. Indeed $\langle g^{11}\rangle=L^\times E^\times$.

On a five-bit line count pairs of a nonzero direction and a nonzero output mask annihilating its polar image. There is at least one mask per direction, since a direction kills itself. Each of the 31 masks also contributes at least one direction because its alternating polar has even rank. Equality at 31 is equivalent both to APN and to rank four for every nonzero mask. Norm components restrict to linear maps on a line and disappear on polarization. This proves that a five-space works exactly when all its 31 nonzero pairs pass eleven rank-four tests.

### Exhaustion and the four marked orbits

The checker computes each five-variable polar on the basis $g^i g^{33j}$, $0\le j<5$. It stores the ten upper entries as linear functions of the twenty input bits and tests rank by binary elimination. Of 1,024 alternating matrices, 868 have rank four. Intersecting the eleven conditions leaves 143,902 admissible pairs.

Input scalings and field automorphisms act on pairs by

$$ (a,b)\mapsto (a^{2^j}g^{3i},b^{2^j}g^{9i}),\qquad 0\le i<341,\quad 0\le j<10. $$

These maps come from substitution $x\mapsto (g^i x)^{2^{10-j}}$ and preserve the norm space. There are 3,410 distinct actions, since the kernel of scaling is $E^\times$ and no nonidentity Frobenius is a scalar on all coefficients. They partition the admissible points into 41 orbits of size 3,410 and six of size 682.

Order point orbits by their least integer. For a desired space choose the first orbit it meets and carry one such point to its least representative $v$. Remove earlier orbits. A quotient vector modulo $v$ has a unique representative with the highest bit of $v$ cleared. Keep precisely those $x$ for which both $x$ and $x+v$ belong to the remaining admissible points. Addition here is exclusive or.

Select four quotient rows in order of increasing highest bit, clearing each selected pivot from all later rows. This is the reduced basis convention with columns read from high to low and rows listed in reverse pivot order. Every quotient space has such a basis. At a step with row $u$, retain later candidates $x$ that pass the pivot conditions and also have $x+u$ in the old pool. Inductively this checks every sum with previously selected rows, because the sums split into two cosets. The pivot conditions already imposed on $x$ and $u$ hold on $x+u$ whenever the new pivot of $x$ is higher. Fewer than three available vectors cannot supply even two more rows with their sum. The search visits 151,240, 1,556,460, 4,305 and 6 rooted prefixes in dimensions two through five.

Taking all scalar and Frobenius images of the six completed spaces and comparing entire spans gives the following disjoint orbits. The numbers in parentheses are generators of the quotient.

* $A=(2,28,101,168,525)$ has 22 images.
* $B=(1037,8259,138087,295627,528543)$ has 682 images.
* $C=(1042,15196,86253,153773,788748)$ has 682 images.
* $D'=(2048,28672,103424,172032,537600)$ has 22 images.

This proves the total of 1,408 with the displayed norm fixed. As an independent test on the four representatives the code takes all 1,023 nonzero derivatives on all 1,024 inputs and requires exactly 512 distinct values for each derivative.

### Forgetting the chosen projection

The pure spaces $A,D'$ have pairs $(gL,0)$ and $(0,gL)$ respectively. Up to output basis these are

$$ F_e(x)=(x^{33},\operatorname{Tr}_{K/L}(g x^e)),\qquad e=3,9. $$

For each mixed space first apply the coefficient action $(i,j)$ above, then pull its functions back by the binary linear permutation $x\mapsto x+g^{32} x^{2^s}$. With $(i,j,s)=(201,1,6)$ the space $B$ becomes $A$. With $(181,1,8)$ the space $C$ becomes $D'$. The checker tests bijectivity and packs the 1,024 evaluations of each coordinate into an integer. Each list of coordinates and its union with the proposed matching list have binary rank ten. This certifies actual linear equivalence.

To separate the classes, attach to every nonzero direction $x$ its annihilating component mask. The fibers are the nonzero elements of 341 two-dimensional binary radicals, each an $E$-line by the rank bound. For every pair of distinct radicals take their binary sum. In the sum count the binary rank of the five masks whose radicals it contains. This statistic survives extended affine equivalence. Indeed polarizing removes affine additions and translations, an invertible binary input change transports the radicals and their sums, and the dual output transformation transports the masks linearly.

For two representatives $x,y$ of different radicals the other three lines in their sum are represented by $x+y,x+\omega y,x+\omega^2 y$. The verifier deduplicates the 5,797 sums by their five labels. The count of sums of mask rank four is zero for $A$ and 31 for $D'$. They are inequivalent. Both classes already have a prime-order symmetry outside type 64. For $\lambda\in L^\times$ of order 31, scaling $x$ by $\lambda$ scales the two outputs by $\lambda^2$ and $\lambda^e$. Consequently [Bellini's Theorem 1 and the type list in §VII](https://arxiv.org/html/2611.18358v1#S7) include these among the known classes. The new enumeration concerns the projection hypothesis.

### Finding all projections in one representative

For a nonzero component mask $u$ let $M_u$ be its binary alternating polar matrix. In a norm projection all 31 nonzero matrices are invertible. For any two distinct such masks $u,v$ the ratio $T=M_u^{-1}M_v$ is multiplication by a member of $L$ outside $\mathbb F_2$, in the coordinates of that projection. This follows from the trace description, which survives taking the binary trace. In particular $T$ has degree five and the projection is spanned by the five matrices $M_u T^i$, $0\le i<5$.

The checker orders each projection by its two least nonzero masks $u<v$. It can skip $u+v<v$ since $u+v$ would be a nonzero mask distinct from $u$ below $v$. It tests the five matrices for membership and independence, all nonzero combinations for invertibility, and $M_u T^5$ for membership in their span. Conversely these tests suffice. They imply that $\mathbb F_2[T]$ is five-dimensional and every nonzero element is invertible. Also $T$ is $E$-linear. In fact scaling both arguments by $\omega$ preserves both binary forms, so the ratio commutes with $\omega$. Symmetry of $M_uT$ makes $T$ self-adjoint for $M_u$ and then for each $M_u T^i$. The binary balancing identities recover the Hermitian ones by varying the second input over $E$-multiples. The recognition theorem applies, and each accepted space is a norm projection.

In both pure representatives exactly 32 projections pass. The displayed norm meets all others only at zero. Each pair among the other 31 shares one nonzero mask. Among their nonzero masks 496 occur once and 155 occur three times. Each shared mask therefore specifies a triple of projections.

For an explicit coordinatization, give the 31 projections formal binary basis vectors and quotient by the sums of the three vectors in each triple. The relation matrix has rank 26. The 31 images are distinct and nonzero, so exhaust the nonzero elements of a five-dimensional binary space. The checker verifies for each pair that their sum labels the third point of their triple. This is precisely the point and line incidence of $\mathrm{PG}(4,2)$.

### All projections in an infinite family

The projection count has a direct explanation. Here allow **any odd** $p\ge5$. Write $q=2^p$, $K=\mathbb F_{q^2}$, $L=\mathbb F_q$, $N(x)=x^{q+1}$, $\sigma=2^k$ with $1\le k<2p$ and $\gcd(k,2p)=1$, and take a noncube $g\in K^\times$. Consider the same pair

$$ (N(x),\operatorname{Tr}_{K/L}(g x^{1+\sigma})). $$

For background on the underlying APN constructions see [Calderini, Budaghyan and Carlet, §§3–5](https://hrcak.srce.hr/en/file/380447). The point here is to count its norm projections. In this section a projection means the binary component space of $N(Px)$ for an invertible $E$-linear input map $P$. We count the spaces, with no ordering of their coordinates. The pair is APN by the line test. On $xL$ for $x\ne0$ the trace coefficient is nonzero, since $L^\times$ consists of cubes whereas $g x^{1+\sigma}$ is a noncube. On $L$ the polar kernel of the power $1+\sigma$ in direction one is $\mathbb F_2$ by coprimality, and scaling handles all other directions.

Write $P(x)=\sum_{i=0}^{p-1}c_i x^{4^i}$. In $N(Px)$ the product indexed by $(i,j)$ has coefficient $c_i c_j^q$ and bit positions $2i$ and $2j+p$ modulo $2p$. The first is even and the second odd, so distinct ordered pairs cannot cancel. All exponents in the two component families have bit differences $p$ or $\pm k$ modulo $2p$. The $L$-valued $N(Px)$ is a linear combination over $L$ of its binary coordinates, so it obeys the same restriction whenever it gives a projection. Distinct indices in the support of $P$ must therefore be neighbors in the cycle on $\mathbb Z/p$ of step $(p+k)/2$. This is a cycle of length $p$ by coprimality. It has no triangle. Hence there are at most two terms.

Postcomposing $P$ by a fourth-power Frobenius iterate and a nonzero scalar preserves its norm component space. Thus $P$ can be taken to be the identity or $P(x)=x+u x^{q\sigma}$. Expansion gives

$$N(Px)=N(x)+N(u) N(x)^\sigma+\operatorname{Tr}_{K/L}(u^q x^{1+\sigma}).$$

For the two-term case the coefficient $u^q$ must lie in $gL^\times$. Indeed, applying $\operatorname{Tr}_{L/2}$ gives the absolute trace coefficient $u^q$ at $1+\sigma$, whose binary doubling orbit has full length $2p$ and is disjoint from the norm orbit. Conversely take $u=(gt)^q$ for any $t\in L^\times$. This gives an invertible $P$ since $u$ is a noncube and $q\sigma-1$ is divisible by three. All terms belong to the original component space. Taking $t=0$ gives the displayed norm.

In the component coordinates $(a,b)$ dual by the $L$-trace to the two outputs, the projection for $t\ne0$ is the graph

$$a=b/t+(Ctb)^{\sigma^{-1}},\qquad C=N(g),$$

where $\sigma^{-1}$ denotes the inverse field automorphism on $L$. This follows by applying the trace with coefficient $b/t$ to the expansion. Two distinct parameters $s,t\ne0$ have one common nonzero mask. Raising their graph equality to $\sigma$ gives

$$b^{\sigma-1}=C(t+s)/(1/t+1/s)^\sigma,$$

which has a unique nonzero solution. Thus there are exactly $q$ projections, and precisely one is disjoint away from zero from all the others.

For a common mask $(a,b)$ with $b\ne0$, the corresponding parameters have reciprocals $X$ satisfying

$$ b^\sigma X^{\sigma+1}+a^\sigma X+Cb=0. $$

If $x,y$ are two different roots, substitute $X=x+(x+y)w$. The result is $A w^{\sigma+1}+B w^\sigma+D w=0$, with $A=b^\sigma(x+y)^{\sigma+1}$, $B=b^\sigma x(x+y)^\sigma$, and $D=A+B$ since $w=1$ is a root. All three coefficients are nonzero, the last because $y\ne0$. For $w\ne0$ divide by $w^{\sigma+1}$ and set $z=1/w$. Then $D z^\sigma+Bz=A$. This has exactly two solutions because one is known and the homogeneous equation has exactly one nonzero root. Neither solution is zero. Counting $w=0$ gives precisely three roots, none corresponding to $X=0$. The shared masks therefore define a Steiner triple system on the $q-1$ projections other than the isolated one. The projective identification above uses the ten-bit check.
