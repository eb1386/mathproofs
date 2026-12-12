STATUS: PROVED

# Crooked binomials in dimensions 11 through 40

In dimension 40, every almost perfect nonlinear (APN) binomial with two distinct quadratic monomials is a Gold map followed by an invertible binary linear map. The calculation excludes all 1,264,368 coefficient classes on the 4,896 supports left in that dimension after elementary reductions.

Across the full range the only additional possibilities are the two constructions of Lilya Budaghyan, Claude Carlet and Gregor Leander. This is a bounded classification. Yves Edel, Gohar Kyureghyan and Alexander Pott previously searched through dimension ten with a broader choice of exponents. [Edel, Kyureghyan and Pott, arXiv:math/0506420, pp. 7–8](https://arxiv.org/pdf/math/0506420#page=7) · [Budaghyan, Carlet and Leander](https://doi.org/10.1109/TIT.2008.928275)

Jürgen Bierbrauer conjectured that the known constructions exhaust crooked binomials up to equivalence. His list features the two families and a sporadic example in dimension ten. We classify the entire range $11\le n\le40$, explicitly accounting for binomials obtained from Gold maps. This clause matters. In dimension 16, for example, $x^3+c x^{12}$ with a noncube $c$ is Gold followed by the invertible map $y\mapsto y+c y^4$, while neither of the two named families occurs in that dimension. The unrestricted conjecture remains open here. [Bierbrauer, A family of crooked functions, Theorems 1 and 2 and conclusion](https://doi.org/10.1007/s10623-008-9227-1) · [Earlier Oberwolfach report, p. 3227](https://ems.press/content/serial-article-files/46142?nt=1#page=47)

## Crooked binomials with arbitrary positive exponents

Use the definition of [Bierbrauer and Kyureghyan, Definition 1 and Theorem 1](https://doi.org/10.1007/s10623-007-9157-3). For each nonzero $a$ the values of $F(x+a)+F(x)$ must form an affine binary hyperplane. We take two distinct positive exponents reduced to the range $1,\ldots,2^n-1$, with both coefficients nonzero.

There are precisely two possibilities. Both terms can have binary weight two and satisfy the criterion below. Alternatively, one exponent is a power of two and the other is a two-bit exponent with cyclic distance prime to $n$. In the latter case the linear term is arbitrary. Thus every crooked binomial here is a Gold map up to extended affine equivalence or belongs to the Budaghyan–Carlet–Leander constructions up to scaling and rotation. We make no classification of arbitrary nonquadratic APN binomials without the hyperplane assumption.

## Exact quadratic criterion

Let $11\le n\le40$ and take a polynomial over the binary field of size $2^n$ with two different exponents $D,E$, each the sum of two distinct powers of two with indices in $\{0,\ldots,n-1\}$. Both coefficients are nonzero. Divide through by the first to obtain $F(x)=x^D+c x^E$. APN means that every equation $F(x+a)+F(x)=b$ has at most two solutions for $a\ne0$.

The map is APN precisely in the following cases.

* The two exponent supports have equal cyclic distance $u$, with $\gcd(u,n)=1$. Write the polynomial as $L(x^{1+2^u})$. The two-term binary linear map $L$ must be invertible.
* For $m=3$ or $4$ write $n=mk$ with $k\ge3$ coprime to $m$. Up to a common rotation and exchange, the index pairs are $\{0,s\}$ and $\{k^2s,s-k^2s\}$ modulo $n$, with $\gcd(s,n)=1$. Put $M=2^n-1$ and $H=M/\gcd(E-D,M)$. The element $c^H$ must have order $2^m-1$. If both families match, either order is sufficient.

In dimension twelve both families match the pair $D=3,E=528$. Here $H=39$ and the two allowed orders are 7 and 15. These examples were known. [Triplicate functions, Table 5](https://doi.org/10.1007/s12095-022-00587-2)

## Proof

### Reduction from crooked binomials

Let $K$ be the field of $2^n$ elements. A derivative in direction $a\ne0$ is constant on each pair $\{x,x+a\}$. If its image is an affine hyperplane, these pairs map bijectively to that image by counting. For a binary quadratic map the derivative is affine linear, so the converse holds whenever the map is APN.

First rule out exponent $2^n-1$. The sum of the derivative values over one representative of each pair equals the sum of $F$ over $K$. A binary affine space of dimension at least two has sum zero, by summing coordinates in an affine basis. But an exponent $2^n-1$ contributes its nonzero coefficient to the field sum, and the other exponent has zero sum. This is impossible.

For the remaining exponents apply [Bierbrauer and Kyureghyan, Theorem 1](https://doi.org/10.1007/s10623-007-9157-3) after normalizing the first coefficient. Both exponents have binary weight at most two. Two linear terms cannot work because all derivatives are constant. With one linear term, subtracting it translates each derivative image and leaves the hyperplane test unchanged. The remaining monomial is APN exactly when its cyclic distance is prime to $n$, by the Gold calculation below. This disposes of all possibilities except the two quadratic terms.

### 1. The three reductions

Throughout, $K=\mathbb F_{2^n}$ and $M=2^n-1$. Each exponent is the sum of two distinct powers of two below $2^n$. Call their positions an edge of cyclic distance $\min(v-u,n-v+u)$ for $0\le u<v<n$. We consider two distinct such edges and nonzero coefficients. A common rotation of their positions raises the output to a power of two, so it preserves almost perfect nonlinearity (APN). Swapping terms followed by normalization inverts the coefficient ratio.

Write $B_F(x,y)=F(x+y)+F(x)+F(y)$. For each fixed $x\ne0$ this is a binary linear function of $y$. All fibers of a linear function that are nonempty have the same size. The derivative in direction $x$ differs only by an additive constant, and the polar kernel already contains $0$ and $x$. Thus APN is equivalent to the absence of any additional polar zero.

**Equal distances.** If both edges have distance $u$, write $F=L\circ G$, where $G(x)=x^{1+2^u}$ and $L(y)=a y^{2^v}+b y^{2^w}$ for distinct $v,w$. The kernel of $y\mapsto B_G(x,xy)$ is the field of $2^{\gcd(n,u)}$ elements. A distance with $\gcd(n,u)>1$ therefore fails before and after composition. Otherwise the image is $x^{1+2^u}\ker T$, where $T$ is absolute trace. Indeed $y+y^{2^u}$ has trace zero and binary rank $n-1$. The trace is nonzero as a linear map since its nonzero polynomial has degree below $2^n$.

Suppose $0\ne c\in\ker L$. To avoid an extra kernel element in every direction one would need $T(c x^{-(1+2^u)})=1$ for every $x\ne0$. Summing gives zero on the left, by the multiplicative power sum since $0<1+2^u<M$, and one on the right. Thus $L$ must be invertible, which is also sufficient. Its nonzero root equation is a multiplicative power equation. By cyclicity the exact test is

$$N_{K/\mathbb F_{2^{\gcd(v-w,n)}}}(a/b)\ne1.$$

For the antipodal edge $u=n/2$ the failed distance test already decides the answer independently of the choice of representation.

**Shared position.** After rotation this gives $F(x)=xL(x)$ with two nonzero coefficients at distinct, nonzero Frobenius shifts. The exclusion is also a consequence of [Berger, Canteaut, Charpin and Laigle-Chapuy, Theorem 6](https://www.rocq.inria.fr/secret/Anne.Canteaut/Publications/BeCaChLa06.pdf#page=10). Here is a direct proof. APN forces $L(x)/x$ to be injective on $K^\times$ by the polar criterion. The missing value must be zero since both the sum of all field elements and the sum of the slope values vanish by the power sum identity.

Write $L(x)=\sum_{j=1}^{n-1}c_j x^{2^j}$. Form the cyclic matrix $A_{r,r+j}=c_j^{2^r}$ with zero diagonal and $0\le r<n$. For each nonzero slope $t=L(x)/x$, the vector of conjugates of $x$ lies in the kernel of $A+\operatorname{diag}(t,t^2,\ldots,t^{2^{n-1}})$. Its determinant as a polynomial in $t$ is monic of degree $M$ with all $M$ nonzero elements as roots. It is $t^M+1$. The coefficient of $t^{\sum_{r\notin J}2^r}$ equals the principal minor indexed by $J$, since different diagonal choices have different binary sums. All nonempty proper principal minors therefore vanish.

The directed graph of the nonzero entries has a cycle shorter than $n$. One of the two shifts alone either decomposes into shorter cycles or gives a Hamiltonian cycle with a chord supplied by the second shift. A shortest cycle admits no extra edge on its vertices, since that edge and a return path would shorten it. The corresponding principal determinant is a single nonzero product, a contradiction.

**Common subfield.** For disjoint edges of different distances $d,f$, a common divisor $h=\gcd(d,f,n)>1$ gives a polar zero at $(x,xt)$ for every nonzero $x$ and every $t\in\mathbb F_{2^h}$. Choose $t\ne0,1$.

### 2. The coefficient test

We use the common-subfield and coefficient-coset test of [Bierbrauer, Theorem 2](https://doi.org/10.1007/s10623-008-9227-1). Here is its derivation in the form used for exhaustive counting.

Write the remaining binomial as $x^D+c x^E$ where $D=2^u+2^v$, $E=2^a+2^b$. Put

$$L=\gcd(M,E-D),\qquad H=M/L.$$

Input scaling by $x\ne0$ followed by output scaling by $x^{-D}$ changes $c$ to $c x^{E-D}$. This power subgroup has order $H$ and equals the kernel of raising to $H$. Thus there are $L$ coefficient classes identified by $c^H$.

Given $t\ne0,1$, put $P=t^{2^u}+t^{2^v}$ and $Q=t^{2^a}+t^{2^b}$. Clearing factors in the polar equation gives $x^D P=c x^E Q$. When $P Q\ne0$, this has a solution $x\ne0$ if and only if

$$c^H=P^H Q^{M-H}.$$

Each such value certifies a distinct rejected class. Squaring the slope squares the value and preserves the exclusion. If $L=1$, use any primitive field element as $t$. No two different Frobenius conjugates of such an element coincide, so both factors are nonzero. That settles the sole class.

### 3. The positive input

[Bierbrauer, Theorem 1](https://doi.org/10.1007/s10623-008-9227-1) already gives the power condition on the coefficients. We spell out a reduction to the original generator constructions to identify the precise classes counted by the program.

For $m\in\{3,4\}$, $n=mk$, $k\ge3$ and $\gcd(m,k)=1$, put $q=2^k$, $R=2^m-1$. Up to common rotation and exchange, a BCL support has the edges

$$\{0,s\},\quad\{k^2s,s-k^2s\}\pmod n,\qquad \gcd(s,n)=1.$$

This is the original shift $i=ks\bmod m$. Reversing the endpoints changes $s$ to $-s$ and exchanges the two moved positions. At every matching support the program verifies $L=R(q-1)$. A coefficient class has order $R$ in the quotient of order $L$ if and only if, with $g$ a primitive field element, it has a representative $g^{(q-1)j}$ with $\gcd(j,R)=1$.

Let $S=M/(q-1)$, a multiple of $R$. Choose $j'$ congruent to $j$ modulo $R$ and to one modulo every prime dividing $S$ but not $R$. The Chinese remainder theorem gives such $j'$, and it is prime to $S$. Then $g^{(q-1)j'}$ has exact order $S$ and is in the given class. The original theorems of Budaghyan, Carlet and Leander apply to it, hence to all coefficients in the class. For three layers $k\ge4$ follows from the hypotheses. In odd dimension Corollary 3 gives almost bentness, which implies APN. For four layers $k$ is odd. [Three layers, Corollary 3](https://eprint.iacr.org/2006/445.pdf#page=13) · [Four layers, Theorem 1](https://eprint.iacr.org/2006/428.pdf#page=5)

There are six classes of order seven and eight of order fifteen on a matching support. These sets are disjoint even in dimension twelve where both supports coincide. Rotation and exchange preserve class order.

### 4. Finite certificate

The verifier enumerates all unordered pairs of two-bit masks and applies exactly the three reductions above. For the remaining supports, the smaller distance $d$ determines a unique rotation of its edge to the least possible mask $1+2^d$. The smaller distance is strictly below $n/2$, so no second rotation works. The other edge has a larger least mask. As a cross-check, the raw number of remaining pairs equals $n$ times the retained number in each dimension.

For each degree the verifier chooses a monic odd binary polynomial of degree $n$ and rejects any polynomial sharing a factor with $X^{2^j}+X$ for $1\le j\le\lfloor n/2\rfloor$. Every reducible polynomial would have an irreducible factor of some such degree $j$, which divides that test polynomial. Residue arithmetic uses shift, XOR and reduction. Field operands are below $2^{40}$ and every intermediate shift before reduction is below $2^{41}$. The largest powers in the program are exponents, evaluated by repeated squaring. No floating arithmetic enters the test.

For each support it computes a set of distinct rejected values as above until it has exactly $L$ minus the number guaranteed by the positive input. The early exit relies only on that independently proved lower bound for survivors. Finding too few values aborts the run. There is no assumption that the trial slopes exhaust the field or follow a probability distribution.

Over the 30 dimensions this counts 54,442 support representatives and 4,207,434 coefficient classes after the reductions. The 4,207,236 exclusions leave exactly the 198 classes supplied by the known constructions. Each dimension passes separately. This proves the stated finite classification.

## Verification

With Python 3.12 and Numba installed, run the following in this folder.

~~~
python check.py
~~~

The final line reads

~~~
supports, classes, expected, excluded = (54442, 4207434, 198, 4207236)
~~~

The counts refer to the supports left after the three reductions and the coefficient classes under input and output rescaling on each normalized support. The 198 survivors are guaranteed by the published constructions. Every other class is excluded by a polar collision. No count here asserts inequivalence under arbitrary coordinate changes.

The exact calculation was repeated using a separately written C++ implementation with different field representations, support enumeration and coefficient indexing. All 30 rows matched. Lean verifies the collision implication in `BinomialCensus.badSlope`. Its axiom report contains only propext, Classical.choice and Quot.sound. The support reductions, positive construction and complete enumeration are not Lean checked yet. Run `lake build` from the repository root.
