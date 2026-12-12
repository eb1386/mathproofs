STATUS: PROVED

# The projective geometry of multiplication projections

On six bits there are eight ways to pick three output components of the map below that give field multiplication up to extended affine equivalence. We count a choice by its span. One span shares no nonzero component with the others. Label the remaining seven by the nonzero three-bit strings. Each pair shares a component with exactly one other span, whose label is the bitwise xor of the pair. This is the Fano plane.

## Statement

Take odd $p\ge3$, $q=2^p$, $L=\mathbb F_q$, $K=\mathbb F_{q^2}$, a noncube $g\in K^\times$ and $1\le k<2p$ with $\gcd(k,2p)=1$. Consider

$$F(x)=(x^{q+1},\operatorname{Tr}_{K/L}(g x^{1+2^k})).$$

A mask is a binary linear combination of the outputs, written as a pair of trace multipliers in $L^2$. Among the $p$-dimensional binary spaces of masks, exactly $q$ give maps extended affine equivalent to multiplication on $L^2$. This allows arbitrary invertible binary input and output changes. One projection is isolated. The other $q-1$ have the point and line incidence of $\mathrm{PG}(p-1,2)$, with a common nonzero mask representing a line.

These projections cover **every nonzero bent mask**. Exactly $(q-1)(q-2)/6$ masks occur three times and $(q-1)(q+2)/2$ occur once. The criterion for a projection is equivalence to multiplication. The theorem does not classify every subspace consisting of bent components and zero.

## Source and scope

[Emanuele Bellini, arXiv 2611.18358, §VII, Conjecture 19](https://arxiv.org/html/2611.18358v1#S7) asks for a classification of ten-bit quadratic triplicate APN functions. The unrestricted conjecture remains open. This theorem concerns the internal geometry of a known family. It extends the [earlier norm calculation](../bellini-norm/README.md) to binary input equivalence, includes six bits and identifies the projective space and the full bent cover for every odd $p\ge3$. The construction and the total bent count have earlier sources cited below.

## Checks

Run `python check.py` in this folder. The field model for the example uses $z^3=z+1$ in $L$ and $\omega^2=\omega+1$ in $K$. Integers encode coefficients of $1,z,z^2$ by ascending bits, with the coefficient of $\omega$ in the next three bits. Thus $g=z+\omega$ has code 10. At $k=1$ the mask $(1,2)$ belongs to the spans labelled 1, 2 and 3.

For each of the two six-bit exponents, the script checks all 181440 invertible changes over the four-element field by testing 2880 representatives modulo scalar multiplication. It finds eight projections and no admissible three-term change. Independently it compares the cover with polar radicals for one noncube at every allowed exponent for $p=3,5,7,9$. The respective counts of masks occurring once and three times are 35 and 7, 527 and 155, 8255 and 2667, 131327 and 43435. The corresponding bent totals are 42, 682, 10922 and 174762.

The full theorem is **not lean checked yet**. Run `lake build` at the repository root. The twelve axiom reports in `Proof.lean` use only propext, Classical.choice and Quot.sound. Lean verifies the label substitution and bijection, unique pair intersection, exact xor incidence, determinant identity and counting arithmetic given the double-count identities. The reduction from binary equivalence, the support classification, the double counts and the bent cover use the written proof.

## Proof

### Conventions and known construction

Set $q=2^p$ for odd $p\ge3$, $L=\mathbb F_q$, $K=\mathbb F_{q^2}$, $E=\mathbb F_4$. Fix $g\in K^\times$ outside the cubes and $\sigma=2^k$ with $1\le k<2p$ and $\gcd(k,2p)=1$. Write $\sigma^{-1}$ for the inverse Frobenius on the indicated field. Let $N(x)=x^{q+1}$ and

$$F(x)=(N(x),\operatorname{Tr}_{K/L}(g x^{1+\sigma})).$$

Denote the binary component with mask $(a,b)\in L^2$ by
$$Q_{a,b}(x)=\operatorname{Tr}_{L/2}(a N(x))+\operatorname{Tr}_{K/2}(bg x^{1+\sigma}).$$

These masks give independent coordinates. In reduced polynomials the norm terms have bit gap $p$. The second trace has bit gaps $\pm k$ modulo $2p$, with a full orbit of $2p$ distinct exponents. Indeed a nontrivial shift stabilizing a two-element set of positions must swap opposite positions, excluded by coprimality. Hence coefficients at $q+1$ and $1+\sigma$ recover $a$ and $bg$. All components vanish at zero and are invariant under multiplication by any $\omega\in E^\times$, since $q+1$ and $1+\sigma$ are divisible by three.

For context, this is a known almost perfect nonlinear (APN) construction. Its polar in direction $x\ne0$ has first output $x^qy+xy^q$, with kernel $xL$. On writing $y=xt$ there, the second polar is $\operatorname{Tr}_{K/L}(g x^{1+\sigma})(t+t^\sigma)$. Its coefficient is nonzero since the trace kernel $L$ contains no noncubes. Indeed $3\mid q+1$ and $L^\times$ consists of cubes in $K$. The fixed field of $\sigma$ on $L$ is binary. Thus the joint polar has kernel $\{0,x\}$, exactly the quadratic APN criterion. For background see [Carlet's construction](https://doi.org/10.1007/s10623-010-9468-7) and [Anbar, Kalaycı and Meidl, p. 2](https://research.sabanciuniv.edu/id/eprint/41561/1/Maiorana_McFarland_akm.pdf#page=2).

### Why binary input changes suffice to recover the field coordinates

A projection is a $p$-dimensional binary space of masks whose components, in some output basis, give a map extended affine equivalent to multiplication $(s,t)\mapsto st$ on $L^2$. We count each space once. This definition permits arbitrary invertible binary linear changes of input and output, translations and addition of an affine function. The norm is equivalent to multiplication. For a generator $\omega$ of $E^\times$, $1,\omega$ form an $L$-basis and $N(s+\omega t)=s^2+st+t^2$. The square terms are binary linear.

Polarizing a quadratic map removes the affine additions and input translations. In particular the polar of any such projection, after a binary output change, equals

$$\beta(Px,Py),\qquad \beta(z,w)=z^q w+z w^q,$$

for a binary linear bijection $P$ on $K$. The alternating form $\beta$ is $L$-bilinear and nondegenerate on this two-dimensional $L$-space. If $M$ is multiplication by $\omega$, the operator $R=PMP^{-1}$ preserves $\beta$ pointwise because every component is invariant under $M$. It follows that $R$ is $L$-linear. For all $c\in L$,

$$\beta(R(cz),Rw)=\beta(cz,w)=c\beta(z,w)=\beta(cRz,Rw).$$

Use surjectivity and nondegeneracy. Now $R$ and $M$ satisfy the same irreducible polynomial $X^2+X+1$ over $L$. Conjugate $R$ to $M$ by an $L$-linear change $S$, for example by sending a basis $z,Rz$ to $1,\omega$. Then $SP$ is $E$-linear. Replacing $P$ by $SP$ multiplies the polar by $\det_L S$, absorbed by the output basis.

The resulting component space agrees with the components of $N(SPx)$ even as functions. The difference of corresponding components vanishes at zero and has zero polar, hence is binary linear. It is invariant under $M$. Since $M-I$ is invertible, this forces the difference to vanish. Conversely any space of norm components under an invertible $E$-linear input change qualifies. This proves that the following search for norm projections is exhaustive under the full binary equivalence in the statement.

### Which input polynomials can occur?

Every $E$-linear map is uniquely $P(x)=\sum_{i=0}^{p-1}c_i x^{4^i}$. These polynomials act linearly, are distinct by their degrees, and their number equals that of all $E$-linear maps. The ordered product of summands $i,j$ in $N(Px)$ has coefficient $c_i c_j^q$ and bit positions $2i,2j+p$ modulo $2p$. One position is even, the other odd. Consequently no two ordered pairs have the same reduced exponent.

When the projection belongs to $F$, its $L$-valued polynomial is a sum of two binary linear output maps applied to the two coordinates of $F$. Each such map on $L$ has the form $\sum_{h=0}^{p-1} d_h z^{2^h}$ with $d_h\in L$, by the same counting argument. This permits only gaps $p$ and $\pm k$. Moreover the coefficient at the exponent with positions $2i,2i+k$ must lie in $g^{4^i}L$. To see this, the second trace has terms with positions $(0,k)$ and $(p,p+k)$. Exactly one of the $2p$ shifted terms contributes at the indicated exponent, by the full orbit computation. Its coefficient is an $L$-multiple of $g^{4^i}$.

Set $r=(p+k)/2$ modulo $p$. Every distinct pair in the support of $P$ must be adjacent on the cycle of step $r$ in $\mathbb Z/p$, because $2r+p\equiv k$ modulo $2p$. This step generates the group by coprimality. For $p\ge5$ the cycle has no triangle, leaving at most two terms.

For $p=3$ suppose all three coefficients are nonzero. For each $i$ the product $c_i c_{i+r}^q$ belongs to $g^{4^i}L^\times$. Multiplication around the cycle gives $N(c_0c_1c_2)\in g^{21}L^\times$, so $g^{21}\in L^\times$. Its order divides both 3 and 7, hence $g^{21}=1$. In the group of order 63 this makes $g$ a cube, a contradiction. This eliminates the extra triangle in dimension three.

### Parametrization of the spaces

Postcomposition of $P$ by a nonzero scalar or a fourth-power Frobenius preserves its norm space. One term gives $D_0=\{(a,0):a\in L\}$. For two terms first rotate the ordered neighboring indices to $0,r$ by a Frobenius power, then scale. Thus $P(x)=x+u x^{q\sigma}$. The coefficient test gives $u^q=gt$ for $t\in L^\times$. Conversely each $u=(gt)^q$ works. It is a noncube, so the equation $x^{q\sigma-1}=u^{-1}$ has no nonzero solution, since $3\mid q\sigma-1$. This proves invertibility. With $C=N(g)$,

$$N(Px)=N(x)+Ct^2 N(x)^\sigma+t\operatorname{Tr}_{K/L}(g x^{1+\sigma}).$$

Applying the binary trace with multiplier $b/t$ gives the projection

$$D_t=\{(a,b): a=b/t+(Ctb)^{\sigma^{-1}},\ b\in L\}.$$

Each $D_t$ for $t\ne0$ meets $D_0$ only at zero. For distinct nonzero $s,t$ a common nonzero mask has $b\ne0$ and is determined by

$$b^{\sigma-1}=C(t+s)/(1/t+1/s)^\sigma.$$

The power $\sigma-1$ permutes $L^\times$ because $\gcd(k,p)=1$. There is exactly one such mask. In particular all $q$ projections are distinct.

### The line through two projections

Label $D_t$ for $t\ne0$ by the unique nonzero $Y\in L$ with $Y^{\sigma-1}=1/t$. A mask $(a,b)$ with $b\ne0$ lies on the projections corresponding to the nonzero roots of

$$b^\sigma Y^{\sigma^2}+a^\sigma Y^\sigma+CbY=0.$$

Indeed, raising the graph equation to $\sigma$ and putting $X=1/t$ gives $b^\sigma X^{\sigma+1}+a^\sigma X+Cb=0$. Substitute $X=Y^{\sigma-1}$ and multiply by $Y$. This is the projective polynomial substitution described by [McGuire and Sheekey, §2.2](https://arxiv.org/pdf/1806.05853). The same label change works for every mask.

This binary linear equation has at most four roots. Write its three coefficients in order as $A,B,D$, where $AD\ne0$. If $x,y$ are roots, put $M(x,y)=xy^\sigma+x^\sigma y$. Substitution gives $A M(x,y)^\sigma=D M(x,y)$. Every nonzero value of $M$ on pairs of roots is therefore the same, since the ratio of two such values is fixed by $\sigma$ on $L$. For distinct nonzero roots $x,y$, the determinant $M(x,y)$ is nonzero for the same fixed-field reason. If $z$ is another distinct nonzero root then $M(x,z)=M(x,y)$. Consequently $M(x,z+y)=0$, which implies $z+y=x$ since $z+y\ne0$.

Conversely the sum of two roots is a root. Thus the unique nonzero mask shared by two labels occurs at precisely those two labels and their sum. These are exactly the points and lines of binary projective space $\mathrm{PG}(p-1,2)$.

### Why the cover contains every bent component

A binary quadratic function on $2p$ variables is bent when every Walsh coefficient has magnitude $2^p$. This is equivalent to trivial polar radical. Indeed, squaring a Walsh sum and grouping pairs by their difference gives $q^2$ times the character sum on the radical for the restriction of the quadratic plus its linear frequency. That restriction is linear here. Thus a trivial radical gives the required magnitude, whereas a nontrivial radical gives either zero or a larger squared magnitude. Every nonzero component of the norm has trivial radical by nondegeneracy of $\beta$ and of the field trace. All masks in the projections except zero are therefore bent.

There are $(q-1)(q-2)/6$ lines, one for each mask occurring three times. Among the $(q-1)^2$ incidences outside $D_0$ this leaves $q(q-1)/2$ masks occurring once. Adding the $q-1$ nonzero masks of $D_0$ gives $2(q^2-1)/3$ different bent masks in the cover.

Here is a direct check that there are no others. The total also follows from the known spectrum for this symmetry, see [Kölsch, Kriepke and Kyureghyan, Theorem 1](https://doi.org/10.1007/s10623-022-01094-4). For $b\ne0$, write $h=bg$ and let $\tau$ act on $K$ by raising to $q\sigma$. Direction $y$ is in the radical of $Q_{a,b}$ precisely when

$$a y^q+h y^\sigma+(hy)^{\sigma^{-1}}=0.$$

This follows by writing the polar as an absolute trace linear in its second argument. Here $\sigma^{-1}$ is on $K$. Raising to $\sigma$ gives $h^\sigma y^{\tau^2}+a^\sigma y^\tau+hy=0$. The fixed field of $\tau$ is $E$ since $\gcd(p+k,2p)=2$. Two $E$-independent roots $y,z$ would give $M=yz^\tau+y^\tau z\ne0$ and $M^\tau/M=h/h^\sigma$ by the same determinant computation. The left side has norm one to $E$. The norm of $h$ to $E$ is a nonidentity element of $E^\times$ because the kernel of this norm is the cube subgroup and $b$ is a cube. The exponent $\sigma$ squares that norm since $k$ is odd. Hence the right side does not have norm one.

Each nontrivial radical is therefore one-dimensional over $E$ and has three nonzero directions. Each nonzero direction kills exactly one nonzero mask because the vectorial polar has binary rank $2p-1$ by APN. The masks with $b=0$ and $a\ne0$ are already known to have trivial radical. Thus exactly $(q^2-1)/3$ nonzero masks are degenerate, leaving precisely the number of bent masks in the cover.
