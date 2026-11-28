STATUS: PROVED

# Seven inequivalent ternary skew Hadamard difference sets

For every odd $`m>7`$, the five sets in Ding, Wang and Xiang's Conjecture 4.3 are pairwise inequivalent. For every odd $`m>7`$ with $`3\nmid m`$, the seven sets in Ding, Pott and Wang's Conjecture 1 are pairwise inequivalent. Equivalence permits any invertible linear change of coordinates over the three-element field followed by any translation. These are 10 and 21 pairwise comparisons in the two respective ranges. [Ding, Wang and Xiang, arXiv:math/0609586, p. 10](https://arxiv.org/pdf/math/0609586#page=10) · [Ding, Pott and Wang, arXiv:1305.1831, p. 11](https://arxiv.org/pdf/1305.1831#page=11)

At degree 11, each construction marks 88,573 of the 177,147 points. Shift the marked points by any nonzero vector and exactly 44,286 still overlap the original marks. The seven sets have identical counts for every shift. A different count, obtained from matrices over the three-element field, takes seven distinct values and separates them. The proof below treats all degrees in the conjectures, including composite degrees.

In dimension five the seven patterns already differed in Ding, Pott and Wang's computations. Here is a way to see the difference on 243 points. Each pattern marks 121 points and retains exactly 60 overlaps after every nonzero shift. Count the marked points lying on at least two affine planes whose nine points are all marked. In the family order specified below, the counts are 0, 35, 80, 70, 60, 36 and 90. An affine change of coordinates carries planes to planes, so these seven counts distinguish the patterns. The verifier enumerates all 32,670 planes.

The original authors constructed the sets and established the comparisons at degrees five and seven. In 2005, Qing Xiang's Theorem 6.2 also stated the two Paley versus Ding–Yuan comparisons for odd degrees greater than three, crediting Ding and Yuan. Their final paper posed the higher-degree comparison as open on p. 1534. We give an independent proof of those two comparisons as part of the joint classification. [Xiang, Theorem 6.2](https://doi.org/10.1016/j.ffa.2005.06.003) · [Ding and Yuan, pp. 1533–1534](https://cse.hkust.edu.hk/faculty/cding/JOURNALS/jct061.pdf#page=9)

## Verification

The complete classification has a written proof and exact finite certificates. Its verification status is **exact check, not lean checked yet**. Lean checks the invariance of the matrix-rank counts, the finite group-action and invariant-subspace lemmas, and specific kernel, scalar and rank identities. The written proof supplies the reductions from every eligible degree to the finite certificates. [Exact verifier](check.py) · [Lean lemmas](Proof.lean)

Run the verifier in this folder. The Python packages below reproduce the tested CPU environment.

~~~sh
python -m pip install numpy==2.5.5 numba==0.68.1 python-flint==0.9.0
python check.py
~~~

The verifier checks the actual overlaps used in the example. Its final comparison counts are

~~~text
five-family comparisons verified 10 of 10
seven-family comparisons verified 21 of 21
~~~

From the repository root, build the Lean files with the pinned toolchain and binary Mathlib cache.

~~~sh
lake exe cache get
lake build
~~~

## Proof

<a id="classification"></a>

### Statements, parameters and earlier results

Set $`K=\mathbb F_{3^m}`$ and $`P=(K^\times)^2`$. In the authors' notation, for $`u\in\{1,-1\}`$ and $`\alpha=3^{(m+1)/2}`$, the sets are $`P`$ and the images of $`P`$ under

```math
\mathrm{DY}(u):y\mapsto y^5-u y^3-y,\qquad
\mathrm{RT}(u):y\mapsto y^{2\alpha+3}+u y^\alpha-y,\qquad
D_u:y\mapsto y^7-u y^5-y^3-u y.
```

The first five sets are pairwise inequivalent at every odd $`m>7`$. All seven are pairwise inequivalent at every odd $`m>7`$ with $`3\nmid m`$. The original equivalence permits any $`\mathbb F_3`$-linear automorphism followed by any translation. The constructions and their difference-set properties are due to the original authors. They proved the degree-five and degree-seven comparisons. Xiang's 2005 survey, Theorem 6.2, also stated the Paley–Ding–Yuan separation throughout odd $`m>3`$. The final Ding–Yuan paper gives the computations in degrees five and seven and asks for the higher degrees on p. 1534. Our signed-moment argument supplies an independent proof of those two comparisons. [Ding and Yuan](https://doi.org/10.1016/j.jcta.2005.10.006) · [Xiang's Theorem 6.2](https://doi.org/10.1016/j.ffa.2005.06.003) · [Ding–Wang–Xiang, Conjecture 4.3](https://arxiv.org/pdf/math/0609586#page=10) · [Ding–Pott–Wang, Conjecture 1](https://arxiv.org/pdf/1305.1831#page=11)

There are four Paley comparisons in the first conjecture and two more in the second. The quartic kernel dimensions distinguish every pair drawn from different nonlinear families. The Ding–Yuan and Ree–Tits sign comparisons use their individual quartic kernels. The seventh Dickson sign comparison uses its quintic kernel. Boundary cases for the Ding–Yuan signs at $`m=9,11,13,15`$ and for the Ree–Tits signs at $`m=9,11`$ are established separately below.

<a id="finite-centers"></a>

### Skew centers and direct computations in degrees nine and eleven

**Center lemma.** For these skew difference sets of size $`k=(v-1)/2`$ in a group of size $`v=3^m>3`$, an affine equivalence preserves the distinguished zero center.

If $`D+t`$ is skew about zero, then $`D`$ and $`-D-2t`$ are disjoint. Suppose $`t\ne0`$, and write $`s=-2t\ne0`$. Partition the group into $`D+s`$, $`-D+s`$, and the singleton $`s`$. The intersections with $`D`$ have sizes $`\lambda=(v-3)/4`$, zero and at most one, respectively. This would give $`k\le\lambda+1`$, whereas $`k-\lambda=(v+1)/4>1`$. Linear maps preserve skewness about zero, so the result applies to any affine equivalence of the listed sets.

**Finite invariant.** Choose an $`\mathbb F_3`$-basis. For each nonzero vector $`t`$ form the symmetric matrix over $`\mathbb F_3`$

```math
M_D(t)=\sum_{x\in D\cap(D+t)}xx^{\mathsf T}.
```

If $`D'=LD`$, then $`M_{D'}(Lt)=L M_D(t)L^{\mathsf T}`$. The number of nonzero $`t`$ giving full rank is therefore invariant under every equivalence allowed by the conjectures. The values below use the order Paley, Ding–Yuan, Ree–Tits, seventh Dickson, with the positive parameter first in each pair.

- For $`m=9`$ the counts in the stated family order are 19682, 12797, 12477, 12641, 12470.
- For $`m=11`$ the counts in the stated family order are 177146, 112300, 113510, 112344, 114830, 113169, 113345.

Thus the degree-nine counts give ten pairwise distinctions and the degree-eleven counts give twenty-one. Degrees five and seven were already established by the authors using triple intersections. The arguments below also apply directly to their published cases. [Verifier](check.py)

<a id="degree-thirteen"></a>

### Degree thirteen

All seven skew Hadamard difference sets $`P,\mathrm{DY}(1),\mathrm{DY}(-1),\mathrm{RT}(1),\mathrm{RT}(-1),D_7(1),D_7(-1)`$ are pairwise inequivalent in the additive group of $`\mathbb F_{3^{13}}`$. This establishes the degree-thirteen cases of both conjectures. [Ding, Wang and Xiang, Conjecture 4.3](https://arxiv.org/pdf/math/0609586) · [Ding, Pott and Wang, Conjecture 1](https://arxiv.org/pdf/1305.1831)

Let $`F:x\mapsto x^3`$ act on $`V=\mathbb F_{3^{13}}`$ viewed as an $`\mathbb F_3`$-space. For each line $`L`$ and six-dimensional linear space $`U`$, form the integer

```math
a_D(L,U)=|\{x\in U:(x+L)\cap D=\varnothing\}|.
```

Count the pairs $`(L,U)`$ at each integer separately. Linear equivalence preserves these counts. For the seven skew sets under consideration, any affine equivalence fixes the origin, as proved in the [main proof](#finite-centers). Each $`D`$ is stable under $`F`$ because its defining polynomial has coefficients in the prime field and Frobenius preserves squares. Nonfixed pairs form orbits of size thirteen. Hence the multiplicity of each integer modulo thirteen is the multiplicity among pairs fixed by $`F`$.

There is exactly one fixed line, the prime field itself. Indeed the only element of $`\mathbb F_3^\times`$ whose thirteenth power equals one is one, and $`x^3=x`$ has exactly three field solutions. The polynomial $`X^{13}-1`$ factors over $`\mathbb F_3`$ as $`X-1`$ times four distinct irreducible cubics. The verifier displays a basis of dimension three killed by each cubic in $`F`$. Their sum with the fixed line is direct by coprimality and has dimension thirteen. Bézout projections in $`F`$ show every invariant subspace is a sum of these components. Each cubic component is simple because its polynomial is irreducible of degree three. Thus exactly six spaces of dimension six are fixed, given by the pairs of cubic components. Multiplicities among the six fixed pairs are strictly below thirteen. The six-entry multiset can therefore be recovered exactly from an equivalence invariant.

The sorted six entries are as follows.

- Paley gives 39, 52, 78, 78, 91, 156.
- DY(+1) gives 52, 65, 78, 78, 78, 78.
- DY(−1) gives 52, 65, 78, 104, 104, 130.
- RT(+1) gives 52, 52, 78, 78, 104, 117.
- RT(−1) gives 91, 91, 117, 130, 130, 143.
- $`D_7(+1)`$ gives 65, 78, 91, 91, 104, 117.
- $`D_7(-1)`$ gives 39, 52, 78, 78, 91, 143.

These seven multisets are distinct. The standalone Python verifier checks the field model $`\mathbb F_3[z]/(z^{13}-z+1)`$ by a complete multiplicative cycle, checks the factorization and its kernel bases, and visits every square in the source of each of the seven defining polynomials. It stores membership only at points needed for the six counts.

<a id="degree-fifteen"></a>

### The two Ding–Yuan signs in degree fifteen

Let $`V=\mathbb F_{3^{15}}`$, $`W=\mathbb F_{3^5}`$ and $`S=\mathrm{DY}(1)\subset W`$. For either upstairs set $`D`$, count the injective ternary linear maps $`j:W\to V`$ with $`j^{-1}(D)=S`$. A linear equivalence upstairs preserves this count. The order-three relative Frobenius acts on the maps by postcomposition because $`D`$ is invariant. Modulo three the count equals its fixed count. For a fixed map the image lies in $`W`$ and fills $`W`$.

The two Dickson polynomials restrict to their base-field permutations. The unique preimage of a base-field point is fixed by relative Frobenius. A nonzero base-field element is a square in $`V`$ precisely when it is a square in $`W`$, since the relative extension degree is odd. Thus the respective intersections with $`W`$ are the corresponding degree-five sets. The fixed-map count for the positive degree-fifteen set is the number of linear automorphisms of $`S`$. For the negative set it is zero by the published inequivalence in degree five.

The linear stabilizer of $`S`$ has order five. A degree-five field automorphism preserves $`S`$, giving the five distinct Frobenius powers. Conversely each linear stabilizer element permutes the points of $`S`$ and therefore the coordinates of its linear trace code. This action is faithful because $`|S|=121>3^4`$, so $`S`$ spans the ambient space. Ding and Yuan's published Table 1 gives code permutation group order five; exhaustive enumeration of the linear stabilizer supplies an additional finite check. The fixed counts are consequently $`5`$ and $`0`$, distinct modulo three. The skew-center lemma finishes the degree-fifteen case. [Ding and Yuan, Lemma 4.8 and Table 1](https://cse.hkust.edu.hk/faculty/cding/JOURNALS/jct061.pdf#page=8) · [Ding–Wang–Xiang, degree-five inequivalence](https://arxiv.org/pdf/math/0609586#page=10)

<a id="signed-degree"></a>

### Low-degree signed moments and the invariant pairing

Let $`V=\mathbb F_p^m`$ of order $`q=p^m\equiv3\bmod4`$, and let $`D`$ be any skew Hadamard difference set in $`V`$. Write $`\sigma=1_D-1_{-D}`$, with $`\sigma(0)=0`$. Its algebraic degree over $`\mathbb F_p`$, using the unique representative of degree at most $`p-1`$ in each coordinate, is **exactly $`m(p-1)/2`$**. Every signed moment $`\sum_{x\in V}\sigma(x)P(x)`$ vanishes modulo $`p`$ whenever the total degree of $`P`$ is below $`m(p-1)/2`$. In characteristic three, this gives degree exactly $`m`$ for all seven families considered here. We use the classical character values of skew Hadamard sets. [Character calculation in Ding, Wang and Xiang](https://arxiv.org/pdf/math/0609586) · [Related divisibility results for generalized skew Hadamard sets](https://arxiv.org/abs/1405.0045)

Let $`\zeta`$ be a primitive $`p`$th root of unity, $`\pi=\zeta-1`$ and $`R=\mathbb Z[\zeta]_{(\pi)}`$. This discrete valuation ring has residue field $`\mathbb F_p`$, and $`p`$ has valuation $`p-1`$ since $`\prod_{j=1}^{p-1}(1-\zeta^j)=p`$ and each factor has valuation one. Put $`h=m(p-1)/2`$. For each nonprincipal character $`\chi`$ of $`V`$, skewness gives $`\chi(D)+\overline{\chi(D)}=-1`$ and the difference-set equation gives $`\chi(D)\overline{\chi(D)}=(q+1)/4`$. Therefore $`\widehat{\sigma}(\chi)^2=-q`$. The sum at the principal character is zero. Every Fourier coefficient of $`\sigma`$ thus belongs to $`\pi^h R`$.

Choose coordinates $`x_i\in\{0,\ldots,p-1\}`$ and write the group ring element as

```math
\sum_x \sigma(x)\prod_i X_i^{x_i}=\sum_{0\le a_i<p} c_a\prod_i(X_i-1)^{a_i},\qquad
c_a=\sum_x\sigma(x)\prod_i\binom{x_i}{a_i}.
```

Evaluating at $`X_i=\zeta^{u_i}`$ for every $`u\in V`$ gives a square evaluation matrix. Its column $`a`$ is divisible by $`\pi^{|a|}`$ for $`|a|=\sum_i a_i`$. Dividing each column by that factor leaves the matrix $`U_{u,a}=\prod_i((\zeta^{u_i}-1)/\pi)^{a_i}`$. Its reduction modulo $`\pi`$ is the evaluation matrix of the monomials $`u^a`$ on $`\mathbb F_p^m`$. This is invertible by univariate interpolation in each coordinate. Thus $`U`$ is invertible over $`R`$. Applying its inverse to the vector of Fourier coefficients shows

```math
p^{\max(0,\lceil(h-|a|)/(p-1)\rceil)}\mid c_a.
```

In particular all $`c_a`$ with $`|a|<h`$ vanish modulo $`p`$. Since the binomial polynomials have invertible leading coefficients in these degrees in each individual variable, their products span the reduced polynomials of total degree less than $`h`$. This proves the moment assertion, also for coefficients in an extension of $`\mathbb F_p`$.

For the upper degree bound, suppose a highest-degree monomial $`x^a`$ of the reduced representative of $`\sigma`$ has $`|a|>h`$. Multiply by $`x^{(p-1)\mathbf1-a}`$, of degree less than $`h`$. Every resulting monomial has degree at most $`m(p-1)`$. A monomial with a nonzero sum over $`V`$ must have each exponent a positive multiple of $`p-1`$. Thus exactly the term coming from $`x^a`$ has a nonzero sum, contradicting moment vanishing. Conversely,

```math
\sigma(x)^2=1-\prod_i(1-x_i^{p-1})
```

has degree exactly $`m(p-1)`$ as a reduced polynomial. Reducing products modulo $`x_i^p=x_i`$ cannot increase their degree. Consequently $`2\deg\sigma\ge m(p-1)`$, proving equality.

For the ternary comparisons this removes a conditional step in the carry tests. When a signed moment of an $`m`$-fold product of linear forms in Moore coordinates has an exponent at least three, replacing $`z_i^3`$ by $`z_{i+1}`$ lowers its degree to $`m-2`$, so the entry is zero for the actual set. The full kernel of the pairing of quadratic forms with degree-$`m-2`$ monomials is therefore an invariant under every invertible linear change of variables.

<a id="paley-dy"></a>

### Paley versus Ding–Yuan

Let $`m\ge7`$ be odd, $`q=3^m`$, $`H=(q-1)/2`$, and $`s\in\{\pm1\}`$. Set $`f(y)=y^5+s y^3-y`$. The two signs give the two Ding–Yuan permutations, with $`s=-u`$ in the authors' parameter. The claim is that $`f((\mathbb F_q^\times)^2)`$ is inequivalent to the Paley squares for every such $`m`$. This separates each image from Paley and does not assert that the two images are mutually inequivalent. The published tables already cover $`m=5,7`$. [Ding and Yuan](https://cse.hkust.edu.hk/faculty/cding/JOURNALS/jct061.pdf) · [Ding, Wang and Xiang, inequivalence question](https://cse.hkust.edu.hk/faculty/cding/JOURNALS/jct071.pdf)

#### Signed degree-$`m`$ moments

Put $`\chi(y)=y^H`$ and $`\sigma(x)=\chi(f^{-1}(x))`$, with both equal to zero at zero. The center lemma reduces affine equivalence to a linear equivalence. If the two sets were equivalent, then for some invertible $`\mathbb F_3`$-linear $`L`$, $`\sigma(x)=\chi(L(x))`$. Indeed, $`f`$ is odd, so the negative of each difference set is exactly its nonsquare-value class. Write $`z_i(x)=x^{3^i}`$ for $`i\in\mathbb Z/m`$, and $`g_i(x)=L(x)^{3^i}`$. The functions $`z_i`$ are an $`\mathbb F_q`$-basis of all $`\mathbb F_3`$-linear forms from $`\mathbb F_q`$ to itself. Their independence follows because a nonzero linearized polynomial of degree at most $`3^{m-1}`$ cannot vanish on all of $`\mathbb F_q`$. Thus the $`g_i`$ are also independent, by invertibility of $`L`$, and
$`\sigma=\prod_i g_i`$.

For each $`g=g_i`$ and every monomial $`T`$ of degree $`m-2`$ in the $`z_i`$, the sum

```math
\sum_{x\in\mathbb F_q}\sigma(x)\,T(x)g(x)^2
```

vanishes in characteristic three. The factor $`g_i^3`$ in the product equals $`g_{i+1}`$ as a function, reducing its total degree from $`2m`$ to $`2m-2`$. Every polynomial of degree less than $`2m`$ in $`m`$ ternary coordinates has zero sum, because each monomial contains a coordinate of exponent zero or one, whose sum on $`\mathbb F_3`$ vanishes. The same reduction proves that for each tester $`T`$, entries $`\sum \sigma T z_i z_j`$ whose digit vector has a coordinate at least three vanish under the hypothesized equivalence.

#### Carry matrices

For digits $`e_i\in\{0,1,2\}`$ put $`k=\sum_i e_i3^i`$. Substitution $`x=f(y)`$ gives the exact moment

```math
\sum_x \sigma(x)\prod_i z_i(x)^{e_i}
 =\sum_y y^H f(y)^k
 =-\mathrm{tr}(B_{e_0}\cdots B_{e_{m-1}}).
```

For $`a,d\in\{0,1,2,3,4\}`$ and $`j=0,1,2`$, set $`(B_j)_{a,d}=[y^{1+3d-a}]f(y)^j`$ over $`\mathbb F_3`$, taking absent powers as zero. To prove the identity, expand $`f(y)^k`$ by Frobenius. Choose exponent $`v_i`$ in its $`i`$-th digit factor $`f^{e_i}`$. The power sum contributes $`-1`$ precisely when $`\sum v_i3^i\equiv H\bmod(q-1)`$. This is equivalent to a unique cyclic sequence of carries satisfying $`v_i+c_i=1+3c_{i+1}`$. Existence follows by starting with $`c_0=(\sum v_i3^i-H)/(q-1)`$ and successively shifting the digit positions. On each cyclic rotation the analogous quotient lies between $`-1/2`$ and $`9/2`$, since $`0\le v_i\le10`$; it is an integer and lies in $`0,\ldots,4`$. Conversely summing the carry equations times $`3^i`$ proves the congruence, and the starting carry is forced. The trace counts exactly these closed paths.

#### Two finite identities for every degree

Index the positions from $`0`$. For $`3\le r\le m-2`$ form $`T_r`$ with digit two at 0, zeros at $`2,r,r+1`$, and ones elsewhere. In the symmetric array of entries $`\sum\sigma T_r z_i z_j`$, $`i\le j`$, the only nonzero positions are $`(1,r)`$ and $`(1,r+1)`$. If these entries are $`A,B`$, then $`A+sB=0`$. In the tester $`T'`$ with zeros at 0 and 1 and ones elsewhere, the three entries at $`(0,0),(m-1,0),(m-1,m-1)`$ are respectively nonzero, zero, zero. Both identities are meant under the hypothesized equivalence for out-of-range digits as above.

The [standalone certificate](check.py) multiplies the three explicit five-by-five matrices for each sign. For each $`B_1`$ it first checks $`B_1^3=B_1`$. In testing a specified entry of the first identity mark $`0,1,2,r,r+1,i,j`$, with coincident marks identified. Every intervening run of unmarked positions consists entirely of $`B_1`$'s. Replace a nonempty such run by one or two positions of the same parity. This preserves the product, cyclic order of the marks, and all required adjacencies. It preserves equality or inequality of the indices, so a claimed zero is still covered by the same assertion in the shortened word. The compressed odd degree lies between 5 and $`7+2\cdot7=21`$, and the translated parameter still satisfies $`3\le r\le m-2`$. For comparing $`A`$ and $`B`$, use the same marks $`0,1,2,r,r+1`$ for both entries. For $`T'`$, mark $`m-1,0,1`$. A shortened word might have degree three; retain two extra unmarked positions when necessary so its degree is at least five (the original degree is at least seven), without changing its product. The program checks every required entry at each odd degree $`5,\ldots,21`$, 11,718 entries per sign. The clipping argument converts these finite checks into the claimed universal identities.

#### The contradiction

Write any one of the $`m`$ required forms as $`g=\sum l_i z_i`$. The tester $`T_r`$ gives $`2l_1(Al_r+Bl_{r+1})=0`$, so whenever $`l_1\ne0`$ we have $`l_{r+1}=s l_r`$ for all $`3\le r\le m-2`$. All rotations obey the same identities. For each $`i`$ with $`l_i\ne0`$, the cyclic block of indices $`i+2,\ldots,i-2`$ consequently has either all zero entries or all nonzero entries, in geometric progression with ratio $`s`$.

If two support indices are not neighbors, the block for one of them has $`m-3\ge4`$ nonzero entries. Every nonzero index then has a nonempty far support, since at most three indices equal or neighbor it. Every position lies in the far block of a support point, so all positions are nonzero. By rotation the ratio $`s`$ then holds for every consecutive pair. All such forms lie in one fixed line over $`\mathbb F_q`$, possibly just the zero subspace if the cyclic signs disagree.

Otherwise the support is a singleton or an adjacent pair. Rotate so it lies in $`\{m-1,0\}`$ with $`l_0\ne0`$. In the tester $`T'`$ only $`l_0^2`$ has nonzero coefficient on these support indices. This contradicts its zero signed moment. We have proved that the required forms span dimension at most one. The independent $`g_0,\ldots,g_{m-1}`$ span dimension $`m`$, finishing the contradiction.

<a id="paley-rt"></a>

### Paley versus Ree–Tits

Let $`m\ge9`$ be odd, $`q=3^m`$, $`t=(m+1)/2`$, and $`s\in\{1,-1\}`$. For the Ree–Tits permutation $`f(y)=y^{2\cdot3^t+3}+s y^{3^t}-y`$, its image of the nonzero squares is inequivalent to the Paley squares under the additive automorphisms and translations allowed by Ding, Wang and Xiang. This proves two of the ten comparisons in their conjecture. The published degree-five and degree-seven comparisons precede this result. [Ding, Wang and Xiang](https://arxiv.org/abs/math/0609586) · [Ding, Pott and Wang](https://arxiv.org/abs/1305.1831)

#### A necessary vanishing moment

Let $`H=(q-1)/2`$, $`\chi(y)=y^H`$ and $`\sigma(x)=\chi(f^{-1}(x))`$. Write $`Z_i(x)=x^{3^{it\bmod m}}`$ for $`i`$ in $`\mathbb Z/m`$. Since $`2t\equiv1\bmod m`$, these are the Frobenius coordinates in a permuted order and $`Z_i^3=Z_{i+2}`$. If the sets were equivalent, the center lemma would give $`\sigma(x)=\chi(Lx)`$ for an invertible ternary linear map $`L`$. Oddness of $`f`$ determines the values on the negatives of the squares, and both functions vanish at zero. For $`g(x)=L(x)`$ and every homogeneous polynomial $`T`$ of degree $`m-2`$ in the $`Z_i`$ we would have

```math
\sum_x \sigma(x)T(x)g(x)^2=0.
```

Indeed $`\chi(Lx)=\prod_{j=0}^{m-1}(Lx)^{3^j}`$, and the three copies of $`Lx`$ can be replaced by the linear form $`(Lx)^3`$. The remaining polynomial has degree at most $`2m-2`$. Every monomial of degree less than $`2m`$ sums to zero on $`\mathbb F_3^m`$, by a coordinate whose exponent is zero or one. Similarly a moment $`\sum_x\sigma(x)\prod_iZ_i(x)^{e_i}`$ of degree $`\sum_i e_i=m`$ vanishes under this equivalence if some digit $`e_i\ge3`$. Replace three equal factors by a single linear form before applying the same argument. [Center lemma](#finite-centers) · [Companion Ding–Yuan proof](#paley-dy)

#### Local transfer matrices

For digits $`0\le e_i\le2`$ substitute $`x=f(y)`$ into the moment. In the $`i`$th factor expand

```math
Z_i(f(y))^{e_i}=(Z_{i+1}(y)^2 Z_{i+2}(y)+sZ_{i+1}(y)-Z_i(y))^{e_i}.
```

Choose $`a_i,b_i,c_i`$ copies of the three terms with sum $`e_i`$. Their weight is $`\binom{e_i}{a_i,b_i,c_i}s^{b_i}(-1)^{c_i}`$ and the resulting exponent of $`Z_i(y)`$ is $`d_i=c_i+2a_{i-1}+b_{i-1}+a_{i-2}`$, between 0 and 8. The power sum on the field equals $`-1`$ exactly when $`\sum_i d_i3^{it\bmod m}\equiv H\bmod(q-1)`$, and equals zero otherwise. Here the original integrand contains $`y^H`$, so the relevant exponent is always positive.

In the natural ternary digit order moving one digit forward moves two positions forward in our index. The congruence is equivalent to the existence of a unique cyclic carry sequence

```math
d_i+h_{i-2}=1+3h_i,\qquad 0\le h_i\le3.
```

To see this, order the digits starting with any chosen least significant position. The initial incoming carry is forced to be the integer quotient of the corresponding rotated exponent minus $`H`$ by $`q-1`$. Multiplication by 3 preserves $`H`$ modulo $`q-1`$, so the rotated quotients are integers exactly when the original congruence holds. Moving the initial digit to the highest position gives the displayed recurrence. The quotients lie between $`-1/2`$ and $`7/2`$ by the digit bounds. Conversely summing the recurrence with the ternary weights gives the congruence.

The old state at site $`i`$ is $`(u,v,w)=(a_{i-2}+h_{i-2},a_{i-1}+h_{i-1},2a_{i-1}+b_{i-1})`$. From the initial 180 possibilities $`0\le u,v\le5`$, $`0\le w\le4`$, choose $`a+b+c=e_i`$ and require $`h=(c+w+u-1)/3`$ to be an integer from 0 to 3. Add the multinomial weight to the transition from $`(u,v,w)`$ to $`(v,a+h,2a+b)`$. For a selected closed sequence of transitions the recurrence and all three state entries are recovered cyclically from its digit choices. Each successful choice contributes exactly one closed walk, counted with its transition multiplicities. The moment therefore equals minus the trace of the product of these three digit matrices $`B_{e_i}`$, multiplied in the cyclic order $`i=0,\ldots,m-1`$. Discarding states on no closed walk in the union of their directed graphs preserves all such traces. The verifier finds 44 remaining states.

#### A five-position polynomial

For each five-digit word $`w`$ of digit sum three define $`T_w`$ to have those powers of $`Z_0,\ldots,Z_4`$ and power one at every remaining position. Let $`T=\sum_w c_w T_w`$ over $`\mathbb F_3`$, with the 18 coefficients for $`s=-1`$ and the 16 for $`s=1`$ given literally in the certificate's table. For every $`i\le j`$ the certificate gives

```math
-\sum_x\sigma(x) T(x) Z_i(x)Z_j(x)
=
\begin{cases}
1 & i=j\in\{0,3\},\\
0 & \text{otherwise}.
\end{cases}
```

As above, terms with digits greater than two are zero under the hypothesized equivalence. [Coefficients and exact verifier](check.py)

The verification covers all odd $`m\ge9`$. It first checks $`B_1^8=B_1^4`$ over $`\mathbb F_3`$ for each sign. In the ordered product protect the initial five positions and any exterior occurrences of $`i,j`$. The exterior splits into at most three unmarked runs of $`B_1`$. Shorten any run of length at least eight to length $`4,5,6`$ or $`7`$ with the same residue modulo four. This preserves the product for every term, the new index coincidences, the five-position window and the parity of $`m`$. If any run shortens, the new length is at least $`5+4=9`$. Its length is at most $`5+2+3\cdot7=28`$, hence at most 27 since it is odd. If no run shortens, the same upper bound applies. Thus it suffices to check the 1,875 upper triangular entries across odd degrees 9 through 27 for each sign.

Write $`g=\sum_i l_i Z_i`$, possible since these coordinates form a basis of the ternary linear maps into $`\mathbb F_q`$. The vanishing moment now gives $`l_0^2+l_3^2=0`$. Applying the same tester rotated by any number of coordinates works because $`f`$ commutes with Frobenius, and every signed moment belongs to the prime field by the transfer formula. Hence $`l_i^2=-l_{i+3}^2`$ for every $`i`$. Each orbit of the shift by three has odd length $`m/\gcd(m,3)`$, forcing $`l_i^2=-l_i^2`$ in characteristic three. All coefficients vanish, contradicting the invertibility of $`L`$.

<a id="paley-d7"></a>

### Paley versus the seventh Dickson sets

Let $`m>7`$ be odd and prime to three. Put $`q=3^m`$, $`K=\mathbb F_q`$ and let $`P`$ be the nonzero squares of $`K`$. For each $`s\in\{1,-1\}`$ put $`f_s(y)=y^7-sy^5-y^3-sy`$. Then **$`f_s(P)`$ is inequivalent to $`P`$ under every affine automorphism of the additive group of $`K`$**. These are two comparisons in Ding, Pott and Wang's Conjecture 1. The authors proved all seven sets pairwise inequivalent for $`m=5,7`$. Their Corollary 1 shows that $`f_s`$ permutes $`K`$ for the degrees here. [Primary paper, especially pp. 4 and 11](https://arxiv.org/pdf/1305.1831)

#### Identities forced by a Paley equivalence

Both sets split $`K`$ into the set, its negative and zero. A skew difference set $`D`$ of size $`k=(q-1)/2`$ has a unique skew center. Indeed, if it also has center $`c`$, then $`D`$ is disjoint from $`2c-D`$. The skew decomposition at zero gives $`D\subseteq(D+2c)\cup\{2c\}`$. For $`c\ne0`$ the intersection of $`D`$ and $`D+2c`$ would have size at least $`k-1`$, exceeding its prescribed value $`(q-3)/4`$. Thus any affine equivalence here fixes zero.

Let $`\sigma`$ take the values $`1,-1,0`$ on $`f_s(P),-f_s(P),\{0\}`$, respectively, in $`K`$. Suppose there is a linear bijection $`L`$ from $`K`$ to itself taking $`f_s(P)`$ onto $`P`$. Put $`H=(q-1)/2`$ and $`z_i=x^{3^i}`$, with indices modulo $`m`$. Every $`\mathbb F_3`$-linear map has a unique expression $`L(x)=\sum_i l_i z_i`$ with $`l_i\in K`$. The $`q^m`$ possible expressions give distinct maps by the polynomial root bound, and there are $`q^m`$ linear maps. Under the assumed equivalence,

```math
\sigma(x)=L(x)^H=\prod_{j=0}^{m-1}L(x)^{3^j}.
```

Each factor is linear in the $`z_i`$. The sum over $`K`$ of any polynomial of total degree less than $`2m`$ in these coordinates vanishes. Expand in a basis of $`m`$ ternary scalar coordinates. Every monomial has a coordinate of exponent zero or one. Its sum over that coordinate vanishes in characteristic three. For every monomial $`T`$ of total degree $`m-2`$, we therefore obtain

```math
\sum_{x\in K}\sigma(x)T(x)L(x)^2=0.
```

The two copies of $`L`$ combine with the $`j=0`$ factor in $`\sigma`$ to give $`L(x)^3`$, which is again linear. The remaining degree is $`2m-2`$. Moreover, in calculating the individual entries $`\sum_x \sigma(x)T(x)z_i z_j`$, any exponent of a $`z_h`$ at least three permits $`z_h^3=z_{h+1}`$. This also lowers the degree to $`2m-2`$. We may therefore assign zero to these entries under the equivalence hypothesis.

#### Computing the remaining entries

Write $`Tz_i z_j=\prod_h z_h^{e_h}`$ with $`0\le e_h\le2`$, and $`k=\sum e_h3^h`$. Since $`f_s`$ is odd and permutes $`K`$, we have $`\sigma(f_s(y))=y^H`$. In $`\sum_y y^H f_s(y)^k`$, write $`f_s(y)^k=\prod_h f_s(y^{3^h})^{e_h}`$. If local terms of degree $`r_h`$ are chosen, their power sum has value $`-1`$ precisely when $`\sum_h r_h3^h\equiv H\bmod(q-1)`$, and zero otherwise. The total exponent is positive because $`H>0`$.

Define seven by seven matrices over $`\mathbb F_3`$ by

```math
B_e(a,b)=[y^{1+3b-a}] f_s(y)^e,\qquad 0\le a,b\le6.
```

The power sum equals $`-\mathrm{tr}(B_{e_0}B_{e_1}\cdots B_{e_{m-1}})`$. Indeed, its congruence is exactly the existence of cyclic integer carries $`r_h+c_{h-1}=1+3c_h`$. Multiplying these identities by $`3^h`$ and adding determines $`c_{m-1}=(\sum r_h3^h-H)/(q-1)`$. The congruence makes it integral. Reducing modulo three and dividing successively gives every other carry and returns to the starting one. Each rotated quotient lies between $`-1/2`$ and $`13/2`$ since $`0\le r_h\le14`$. Thus the seven matrix states include every possible carry. This counts each contributing degree selection with its polynomial coefficient.

Use two monomials $`T`$. Their first five exponents, in increasing order of $`h`$, are $`10002`$ and $`00012`$. All later exponents are one. Both total $`m-2`$. For each tester let $`A`$ be the symmetric matrix of **trace** entries, assigning zero at a coordinate power of at least three as above. Its negative gives the actual moment matrix under our hypothesis. Direct multiplication gives the following identities.

```math
-s\,l^\mathsf{T} A_{10002}l=l_2(l_3-l_1-s l_2),\qquad
 -l^\mathsf{T} A_{00012}l=l_2(l_1+s l_0).
```

Here is a finite certificate for every qualifying degree. In each sign the transfer matrices satisfy $`B_1^8=B_1^2`$. Apart from the five fixed entries and at most two additional marked exterior positions, all transfer factors are $`B_1`$. The exterior has at most three runs of unmarked ones. Subtract six from any run of length at least eight, repeating until all have length at most seven. The resulting degree is at most $`5+2+3\cdot7=28`$. The marked locations keep the same relative order. The reduction preserves the degree modulo six. If the resulting degree falls below eleven, an actual shortening occurred, so restore six entries to that shortened run. Its new degree is between eleven and sixteen and the matrix product stays unchanged. Exterior diagonal increments at an original one give an exponent three and have already been assigned zero. Therefore it suffices to check $`m=11,13,17,19,23,25`$. [Standard-library certificate checking all 4,404 entries and both periodicity identities](check.py)

Rotating the exponents leaves the trace calculation valid and translates the identities. Thus at every index $`i`$,

```math
l_i(l_{i+1}-l_{i-1}-s l_i)=0,\qquad l_i(l_{i-1}+s l_{i-2})=0.
```

Suppose $`l_i\ne0`$. The second rule gives $`l_{i-1}=-s l_{i-2}`$. The first at $`i-1`$ now reads $`l_{i-1}l_i=0`$, so $`l_{i-1}=0`$. The first at $`i`$ gives $`l_{i+1}=s l_i\ne0`$. The second at $`i+1`$ then gives $`l_{i+1}l_i=0`$, a contradiction. Hence $`L=0`$, contradicting bijectivity.

<a id="positive-kernels"></a>

### Quartic generators for Ding–Yuan and Ree–Tits

Let $`R=\mathbb F_{3^m}[z_0,\ldots,z_{m-1}]/(z_0^3,\ldots,z_{m-1}^3)`$ in the Frobenius coordinate order of each construction, and let $`K_4(D)`$ consist of $`G\in R_4`$ for which $`\sum_x\sigma(x)G(x)T(x)=0`$ for every monomial $`T`$ of degree $`m-4`$. In this formula any term with an exponent at least three vanishes, because it reduces to a lower signed moment. The kernel dimension and its orbit under linear substitutions are intrinsic. [Signed-degree theorem](#signed-degree)

**Ding–Yuan.** For every odd $`m\ge9`$ and each parameter $`s`$ in $`y^5-sy^3-y`$, the kernel contains all cyclic translates of

```math
x^2yz,\qquad x^2yw-x^2z^2-sxyz^2,
```

where $`x,y,z,w`$ are successive ordinary Moore coordinates. These $`2m`$ forms are linearly independent. Each first polynomial is a distinct monomial. In the second, the monomial $`x^2yw`$ has its unique doubled variable at the starting site and support offsets $`0,1,3`$, different from the other displayed terms and their translates.

**Ree–Tits.** In coordinate order $`z_i=x^{3^{i(m+1)/2\bmod m}}`$ put $`x=z_i`$, $`y=z_{i+1}`$, $`z=z_{i+2}`$ and $`Q_i=\sum_{j=0}^{m-1}(-1)^j z_{i+j}^2`$. For every odd $`m\ge9`$ and each parameter $`s`$, the kernel contains

```math
P_i=x^2y^2-sx^2yz-x^2z^2+sxyz^2+y^2z^2,\qquad
G_i=x^2Q_i,\qquad H_i=xyQ_i+s x^2y^2.
```

Together these have dimension $`3m-1`$. In the basis of pair-of-squares monomials, the row for $`G_i`$ has opposite nonzero coefficients to the row for $`G_j`$ in column $`z_i^2z_j^2`$, and all other rows vanish there. Hence the only dependence among the $`G_i`$ is their sum. Modulo the $`G_i`$, the $`P_i`$ are independent via the coefficient of $`z_i^2z_{i+1}z_{i+2}`$, which is unique among them when $`m\ge9`$. Finally, $`z_i z_{i+1}z_{i+4}^2`$ distinguishes $`H_i`$ from every local $`P_j`$, the pure-square expressions and the other $`H_j`$.

**Verification.** Start with the carry matrices $`B_e`$ for digits $`e=0,1,2`$ in the existing signed-moment proofs. Give an edge $`a\to b`$ labelled $`e`$ the cost $`e-1`$. The verifier constructs and checks a potential $`h`$ satisfying $`h(b)-h(a)\le e-1`$ on every nonzero edge. All closed walks for a word of total digit weight $`m`$ have total cost zero. Each contributing edge therefore achieves equality, and all others may be deleted. Keeping only edges inside strongly connected components leaves five states for Ding–Yuan and thirteen for Ree–Tits.

For a local relation $`G`$ of length $`w`$, enumerate the $`3^w`$ possible tester subwords and sum the corresponding local matrix products with the coefficients of $`G`$. For the two Ding–Yuan relations every sum is the zero matrix. For $`P_i`$, $`w=3`$, so the exterior has even length. Each sum pairs to zero under trace with the entire algebra generated by the two-letter products. Its dimension is 53. Taking the cyclic trace thus proves the identities independently of the exterior length.

For $`G_i,H_i`$, place the first two sites separately. At exterior site $`j=0,\ldots,m-3`$ with tester digit $`e`$, use a two by two block matrix with diagonal blocks $`-B_e,B_e`$, upper-right block $`B_{e+2}`$ (zero on overflow), and bottom-left block zero. Its product's upper-right block sums the one marked insertion with the alternating sign $`(-1)^j`$. The exterior has odd length, so its products lie in the span of an even-length product followed by one generator. The two-letter algebra has dimension 74. For each tester pair on the first two sites, direct trace pairing against this spanning set verifies exactly the two formulas. [Finite algebra certificate](check.py)

<a id="dy-quartic"></a>

### The Ding–Yuan quartic kernel

For each odd $`m>7`$, the two Ding–Yuan sets are inequivalent to each other and to both Ree–Tits sets under the affine group of the additive group of $`K=\mathbb F_{3^m}`$. These are five comparisons in Ding, Wang and Xiang's Conjecture 4.3. We use the sign $`s=\pm1`$ in $`f_s(y)=y^5-sy^3-y`$ and take the image of the nonzero squares under $`f_s`$. [Ding–Yuan construction](https://cse.hkust.edu.hk/faculty/cding/JOURNALS/jct061.pdf) · [Ding–Wang–Xiang, Conjecture 4.3](https://arxiv.org/abs/math/0609586)

#### The kernel

Write $`z_j(x)=x^{3^j}`$, with cyclic subscripts, and $`R=K[z_0,\ldots,z_{m-1}]/(z_j^3:0\le j<m)`$. For the difference set $`D`$, let $`\sigma`$ take values $`1,-1,0`$ on $`D,-D,\{0\}`$, respectively. Its signed moments vanish below degree $`m`$. A cube of a Moore coordinate therefore makes a degree-$`m`$ signed moment zero, since it evaluates as one linear factor. Consequently $`T\mapsto\sum_x\sigma(x)T(x)`$ induces a well-defined functional on $`R_m`$. Let $`K_4(D)`$ be the nullspace in $`R_4`$ of its pairing with $`R_{m-4}`$ by multiplication. This construction is invariant under ternary linear changes of coordinates, since the $`z_j`$ form a basis of the scalar-extended linear forms. The unique skew center of each set ensures that affine equivalence between the displayed sets is linear. [Signed moment theorem](#signed-degree) · [Skew center argument](#paley-d7)

**Theorem.** The Ding–Yuan kernel has dimension exactly $`2m`$. A basis is formed by the rotations of

```math
z_0^2z_1z_2,\qquad z_0^2z_1z_3-z_0^2z_2^2-s z_0z_1z_2^2.
```

To calculate the pairing, use five states and the three matrices $`B_e(i,j)=[y^{1+3j-i}]f_s(y)^e`$ for digits $`e=0,1,2`$. A degree-$`m`$ word without overflow has signed moment equal to the negative trace of its cyclic matrix product. Indeed, after substituting $`x=f_s(y)`$, the signed summand has factor $`y^{(3^m-1)/2}`$. Summing powers requires the local exponents in the expansion to yield $`(3^m-1)/2`$ modulo $`3^m-1`$. The corresponding cyclic base-three carries are unique and in the range $`0,\ldots,4`$. [Complete carry derivation](#paley-dy)

Assign levels $`(0,1,1,1,2)`$ to the five states. Each nonzero edge in $`B_e`$ increases level by at most $`e-1`$, as the three explicit matrices verify. A closed walk with total digit weight $`m`$ has zero total level change, equal to the sum of these bounds. Retain the edges attaining the bounds, then discard edges between distinct strongly connected components. Both changes preserve the trace for every weight-$`m`$ word. Henceforth $`B_e`$ denotes these restricted matrices.

For either proposed basis generator, multiply the three or four local matrices for each possible tester subword, adding the exponent word of each term in the generator before multiplication. Discard a term on overflow. For all $`3^3`$ or $`3^4`$ tester subwords, respectively, the indicated matrix sum is zero. This gives kernel inclusion for all cyclic rotations. The monomials with local digit patterns 211 and 2101 occur uniquely as the first monomials of the indicated generators, also among all their rotations. The $`2m`$ generators are therefore independent. By subtracting their multiples we may **normalize** any putative further kernel vector so all its coefficients with these patterns vanish. We will show all its remaining coefficients vanish.

#### Tests supported between long runs

An interval of $`L\ge2`$ tester digits consisting of $`L-2`$ ones followed by two twos has product $`(-1)^{L-2}E_{04}`$. In fact $`B_2^2=E_{04}`$ and $`B_1E_{04}=-E_{04}`$. Any positive increment to its digits causes overflow or a level increase greater than two, so gives the zero matrix. Call such an interval a guard.

Put a window of length $`w`$ between consecutive guards. Its boundary entry in the full trace is $`(4,0)`$. To isolate a monomial that contributes weight $`r`$ in this window, use all tester words of weight $`w-r-2`$ there. An exponent word $`\alpha`$ can yield a nonzero entry only if $`|\alpha|=r`$, because the level decrease across the window is two. Assemble the matrix of these entries, indexed by the testers and all words of weight $`r`$. On overflow use zero. If $`r=4`$, a word fully containing a normalized pivot 211 or 2101 may be omitted: any such column has coefficient zero globally. A linear combination of testers isolates the desired local monomial whenever the corresponding coordinate unit is in the row space. The verifier computes this over $`\mathbb F_3`$ by reduced row echelon form.

Multiply a local tester of this type on each window, separating consecutive windows by guards. Every positive exponent outside the windows is killed. Each window must have exactly the designated weight for the trace to survive, and the local tests select its full word. Thus the product tests exactly the desired global coefficient of a normalized vector, up to a nonzero scalar. Its total degree is $`m-4`$: each guard contributes two above its length, each window contributes $`r+2`$ below, and the windows contain all four marked exponents.

#### Finite reduction

Use all window lengths from 3 through 12 and local target weights 1 through 4. The 1,388 successful units for each sign are indexed by window length and exponent word. A cyclic quartic word has positive digits $`(2,2)`$, $`(2,1,1)`$ or $`(1,1,1,1)`$ up to rotation. Record the nonnegative gaps of zeros after its positive digits. Replace each gap $`g\ge16`$ by 16 or 17 of the same parity. A valid tiling of the shorter word lifts to the original. A gap of at least 16 cannot be spanned by a single window of length at most 12, and successive windows always have a guard between them. Lengthen that guard by the required amount. If shortening actually occurs, the smaller degree is already at least 18, so the odd-degree lower bound is preserved.

The verifier enumerates every capped gap pattern with odd degree at least nine, discarding the normalized pivots. For each cyclic starting site and leading window margin it groups consecutive positive digits into windows, varying both margins subject to leaving at least two intervening zeros for each guard. After processing a prefix it needs only the smallest used trailing margin: a smaller margin leaves every later choice available. For both signs the only untiled capped pattern containing a gap of at least 16 is $`(2,2)`$ with gaps $`(6,17)`$ up to rotation. At every degree $`m\ge19`$ any untiled pattern thus has two squares at cyclic distance seven, including the explicitly checked capped patterns with all gaps shorter than 16.

For this last orbit use an eleven-site window and a single guard in the complement. Within the window the two squares can occupy $`(i,i+7)`$ for $`0\le i\le3`$. The opposite cyclic distance $`m-7`$ exceeds ten. The row space of testers of weight five contains the coordinate unit for $`i=2`$ on these four columns. Rotating the window removes the entire orbit. For $`9\le m\le17`$ the verifier instead evaluates full cyclic trace entries on all residual columns, including their rotations. The full column ranks for **each** sign are

At degrees 9, 11, 13, 15, 17 the respective full column ranks are 396, 858, 156, 135, 629.

The fixed random seed only selects test rows. A full rank is an exact certificate. Extension of scalars preserves rank. This proves the kernel theorem. [Exact certificate](check.py)

#### Inequivalence

For either Ree–Tits sign the quartic kernel contains an explicit subspace of dimension $`3m-1>2m`$. Its three families of generators and finite matrix identities are independently recorded. Kernel dimension gives all four comparisons with the Ding–Yuan sets. [Ree–Tits kernel lower bound](#positive-kernels) · [Lower-bound verifier](check.py)

For $`m\ge17`$, the linear forms annihilating some nonzero polynomial in the displayed Ding–Yuan quartic kernel form precisely the union of the coordinate lines $`Kz_i`$. The support and coefficient argument is given in full in the linked lemma. Thus a linear equivalence between signs would be $`x\mapsto cx^{3^j}`$ with $`c\ne0`$. Both sets are stable under Frobenius. In the second kernel generator the ratio of the first two coefficients then forces $`c^{12}=1`$. Since $`m`$ is odd, this gives $`c=\pm1`$. Neither scalar changes the ratio of the third coefficient to the second, so the signs would agree. The direct finite certificates handle $`m=9,11,13`$, and the base-five lifting theorem handles $`m=15=5\cdot3`$. [Linear-form rigidity and scalar calculation](#dy-lines) · [Degrees 9 and 11](#finite-centers) · [Degree 13](#degree-thirteen) · [Degree 15 lifting](#degree-fifteen)

<a id="dy-lines"></a>

### Recovering coordinates from the Ding–Yuan kernel

Work over $`k=\mathbb F_{3^m}`$ in $`R=k[z_0,\ldots,z_{m-1}]/(z_i^3)`$, with cyclic indices. Assume $`m\ge17`$. For $`s=\pm1`$ let $`V_s`$ be the span of the translates of

```math
A_i=z_i^2z_{i+1}z_{i+2},\qquad
B_i=z_i^2z_{i+1}z_{i+3}-z_i^2z_{i+2}^2-sz_i z_{i+1}z_{i+2}^2.
```

The following algebraic statement has no conjectural input: the projective lines of linear forms $`g`$ satisfying $`gF=0`$ for some nonzero $`F\in V_s`$ are precisely the coordinate lines $`kz_i`$.

Each $`z_i A_i`$ vanishes. Conversely fix a nonzero coefficient $`g_k`$ of $`g`$. Take any monomial $`v`$ with nonzero coefficient in $`F`$. If every variable of $`v`$ were at cyclic distance greater than three from $`k`$, then the surviving monomial $`z_k v`$ in $`gF`$ could receive no other contribution. Indeed $`v`$ has degree four, and removing a variable other than $`z_k`$ from $`z_k v`$ leaves a variable of $`v`$ at distance greater than three from $`k`$. Such a monomial cannot belong to any generator, all of whose supports lie in four consecutive positions. Thus every monomial of $`F`$ includes some site at distance at most three from $`k`$. All its sites then lie between $`k-6`$ and $`k+6`$ on the cycle. No variable outside the support interval of $`F`$ may occur in $`g`$, since its product with any chosen monomial of $`F`$ has a coefficient with no other source. The interval unwraps in the linear order because $`m\ge17`$ leaves a gap of at least four sites. The monomials by which the $`A_i,B_i`$ are recognized are distinct. In particular every generator appearing with nonzero coefficient is supported in the unwrapped interval in its original forward order.

Translate the least variable index in $`F`$ to zero and write

```math
F=z_0^2[a z_1z_2+b(z_1z_3-z_2^2)]-s b z_0z_1z_2^2+F_1,
\qquad g=g_0z_0+g',
```

where $`F_1`$ is a combination of the generators beginning at indices at least one. At least one of $`a,b`$ is nonzero. If $`g_0\ne0`$, the coefficient of $`z_0`$ in $`gF`$ gives $`g_0F_1=s b g'z_1z_2^2`$. A combination of these generators divisible by $`z_1 z_2^2`$ is zero: generators starting later than one have a monomial missing $`z_1`$, while $`A_1`$ and the first monomial of $`B_1`$ have insufficient exponent at $`z_2`$. These test monomials occur in no other generator. Hence $`F_1=0`$ and $`b g'z_1 z_2^2=0`$. If $`b\ne0`$ this forces $`g'`$ to be proportional to $`z_2`$. The coefficient of $`z_0^2 z_1 z_2 z_3`$ forces that proportionality coefficient to vanish. Now the term $`-s b g_0 z_0^2 z_1z_2^2`$ survives, a contradiction. Thus $`b=0`$, and the $`z_0^2`$ coefficient gives $`g'z_1z_2=0`$. Every nonzero linear form in the variables of $`g'`$ multiplies $`z_1z_2`$ nontrivially, so $`g'=0`$.

If $`g_0=0`$ and $`b\ne0`$, the $`z_0`$ coefficient similarly gives $`g\in k z_2`$. The $`z_0^2z_1z_2z_3`$ coefficient then gives $`g=0`$. If $`b=0`$ the $`z_0^2`$ coefficient gives $`a g z_1 z_2=0`$, again impossible. This proves the claimed characterization.

Suppose that for some degree $`m`$ the intrinsic degree-four signed-moment kernel of each Ding–Yuan family is exactly its $`V_s`$. A ternary linear equivalence induces an automorphism on $`R`$ and sends one such kernel to the other. It must permute the coordinate lines just recovered. In the usual Moore coordinates $`z_i(x)=x^{3^i}`$, the pullback of $`z_0`$ then forces the equivalence to be $`x\mapsto c x^{3^v}`$. Both families are Frobenius invariant, so only the scalar $`c`$ matters. Its action on $`B_0`$ preserves the ratio of the first two coefficients only when $`c^3c^{27}=c^{18}`$. Each monomial in $`B_0`$ singles out its generator, so the ratio is necessary. Thus $`c^{12}=1`$. When $`m`$ is odd, $`\gcd(12,3^m-1)=2`$, giving $`c=\pm1`$. These scalars preserve the displayed ratio of the third coefficient to the second as well, forcing the same $`s`$ on both sides.

<a id="d7-quartic"></a>

### The seventh Dickson quartic kernel is zero

For every odd $`m>7`$ coprime to three, neither of the two seventh Dickson sets in Ding, Pott and Wang's Conjecture 1 is affine-equivalent to any of the two Ding–Yuan or two Ree–Tits sets. This gives eight pairwise comparisons throughout the conjecture's degree range. We prove that the seventh Dickson sets have zero kernel for a quartic form pairing. Each of the four other sets has a nonzero kernel. [Ding–Pott–Wang, Conjecture 1](https://arxiv.org/pdf/1305.1831) · [Ding–Wang–Xiang, Conjecture 4.3](https://arxiv.org/pdf/math/0609586)

#### The invariant

Let $`K=\mathbb F_{3^m}`$, let $`z_i=x^{3^i}`$ and let $`R=K[z_0,\ldots,z_{m-1}]/(z_0^3,\ldots,z_{m-1}^3)`$. For a skew difference set $`D`$ with center zero write $`\sigma=1_D-1_{-D}`$. The degree-$`m`$ linear functional $`F_D(P)=\sum_{x\in K}\sigma(x)P(x)`$ descends to $`R_m`$. A cube of a Moore coordinate reduces to a linear function, and all signed moments of degree less than $`m`$ vanish. Thus the dimension of

```math
K_4(D)=\{G\in R_4:F_D(GT)=0\ \text{for every }T\in R_{m-4}\}
```

is invariant under invertible ternary linear changes of coordinates. The Moore forms give a basis over $`K`$ of all linear forms with coefficients extended to $`K`$, by the polynomial root bound. The center-zero normalization reduces affine equivalences to linear ones by the skew-center uniqueness argument. [Signed-degree theorem](#signed-degree) · [Center argument](#paley-d7)

The quartic $`z_0^2z_1z_2`$ belongs to this kernel for both Ding–Yuan signs. For Ree–Tits use the Frobenius ordering with step $`(m+1)/2`$ and its first three forms $`x,y,z`$. A nonzero kernel element is $`x^2y^2-sx^2yz-x^2z^2+sxyz^2+y^2z^2`$ for sign $`s`$. The local matrix relations proving both statements have a degree-independent finite certificate. [Proof of the positive kernel bounds](#positive-kernels) · [Certificate](check.py)

#### Seventh Dickson carry matrices

The two seventh Dickson sets are images of the nonzero squares under the odd permutations $`f_s(y)=y^7-sy^5-y^3-sy`$, $`s=\pm1`$. For a degree-$`m`$ digit word $`d`$ without a digit exceeding two, its signed moment is minus the trace of the product of the seven-state matrices

```math
B_e(i,j)=[y^{1+3j-i}]f_s(y)^e,\qquad 0\le i,j\le6,\quad 0\le e\le2.
```

The trace closes the carries cyclically. A digit above two contributes zero. Assign levels $`(-2,-1,-2,-1,0,-1,0)`$ to the seven states. On every nonzero entry $`i\to j`$ of $`B_e`$, the level increase is at most $`e-1`$. In a closed walk of total digit weight $`m`$ the increases sum to zero, as do these upper bounds. Delete all entries for which the inequality is strict. Henceforth each nonzero product on a word of length $`L`$ and weight $`w`$ increases level by exactly $`w-L`$. The verifier checks the inequalities before deleting anything. [Derivation of the cyclic trace formula](#paley-d7)

Fix a quartic monomial with exponents $`\alpha`$, arranged around the cycle. We construct linear combinations of tester monomials that vanish on every other quartic monomial and give a nonzero pairing with this one. It is enough for this construction to work on a subset of the monomials if the columns indexed by the rest have full rank after removing the isolated columns.

#### Local tests

Write $`P(e+\beta)`$ for the product of the restricted matrices on a consecutive interval, with value zero in case of digit overflow. The digits $`e`$ describe a tester, and $`\beta`$ describes the local exponents of an arbitrary quartic monomial. Every interval calculation below uses one fixed total degree for $`e`$. Independent local linear combinations therefore multiply to an admissible global polynomial tester.

* A guard occupies an interval of $`L\ge5`$ zeros of $`\alpha`$ and uses testers of weight $`L+2`$. Any positive increment $`\beta`$ would increase the level by at least three, which is impossible. At weight exactly $`L+2`$ only entries from a minimum-level state $`a\in\{0,2\}`$ to a maximum-level state $`c\in\{4,6\}`$ can survive. At length five the span in this two by two rectangle has rank four, so one may prescribe the matrix unit $`E_{ac}`$. For longer intervals prefix digit ones. The digit-one matrix acts invertibly on the two minimum-level states, so the four units remain available.
* On a left interval of length $`L`$ let $`r=|\alpha|`$ on that interval and use testers of weight $`L-r`$. Starting from maximum-level row $`c`$, a local test must give the row $`e_c^\mathsf T`$ for $`\beta=\alpha`$ and the zero row otherwise. Only $`\max(0,r-2)\le|\beta|\le r`$ are possible by the levels. Assemble a matrix whose rows are all testers of that weight and whose columns are $`(\beta,j)`$ with $`j`$ a possible end state. The required tester exists if the row space contains the coordinate unit at $`(\alpha,c)`$. On a right interval impose the corresponding ending-column test at state $`a`$. Reversing the word and transposing the matrices gives the same test with reversed levels.
* A central interval is entered at $`c`$ and left at $`a`$. For its local weight $`r`$ use testers of weight $`L-r-2`$. The scalar $`(P(e+\beta))_{ca}`$ can be nonzero only at $`|\beta|=r`$. Again use exact row reduction to test whether the scalar can be prescribed as one on $`\alpha`$ and zero on all other local words of weight $`r`$.

After the guard, place any number of left intervals, one central interval and any number of right intervals before returning to the guard. Starting from the guard's chosen row at one end and column at the other, the product trace is one for $`\alpha`$ and zero on every other quartic monomial. This follows by multiplying the left rows in forward order and the right columns in reverse order, then evaluating the central scalar. The tester weights sum to $`m-4`$ since the guard contributes $`+2`$, the central interval contributes $`-2`$, and the required exponents sum to four. The common minus sign of the moment has no effect on isolation.

#### Finite reduction and exhaustive verification

The implementation uses left intervals of length at most ten, right intervals of length at most nine and central intervals of length at most eleven. It records successful local tests by reduced row echelon form over $`\mathbb F_3`$. A coordinate unit lies in the row space exactly when a reduced row is supported on that coordinate alone. In particular each of the four possible boundary states permits a left or right interval of **six zeros** preserving that state.

The nonzero digits of $`\alpha`$ have cyclic order $`(2,2)`$, $`(1,1,2)`$ or $`(1,1,1,1)`$ up to rotation. Between them, replace every gap of $`g\ge12`$ zeros by $`12+((g-12)\bmod6)`$ zeros. Any successful tiling at the shorter length lifts to the original. If a shortened gap includes part of the guard, the guard can be lengthened at that position. Otherwise a run of 12 zeros has a tile boundary in it because all other tiles have length at most eleven. Insert length-six zero tiles there using the state on that side of the central interval. This argument works independently in every shortened gap and preserves the degree modulo six.

Enumerate the 32,337 resulting cyclic mark and gap configurations with each gap between zero and 17. For $`(1,1,2)`$ the double digit fixes the starting orientation. For equal marks the verifier takes the lexicographically least rotation of the gaps. A dynamic program tries each gap as guard, then walks forward across allowed left, central and right intervals. It may leave some of the guard gap for neighboring tests. An accepted configuration has an explicit tiling. We use only this implication, as all unaccepted configurations are checked separately. For either sign, every failed pattern of degree congruent to one or five modulo six has all gaps shorter than 12. It therefore cannot represent any longer degree.

Above degree seven the failed patterns, including all cyclic rotations, give exactly 880 columns at degree 11, 1,469 at degree 13, 119 at degree 17 and 19 at degree 19. For each degree the verifier constructs tester words of weight $`m-4`$, omits overflows, evaluates actual cyclic traces and performs elimination over $`\mathbb F_3`$. All four ranks equal the indicated column counts, for both signs. The fixed random seed merely chooses tester rows. A full rank is an exact witness, unaffected by the probability of finding one. Scalar extension to $`K`$ preserves rank. Thus $`K_4(f_s(P))=0`$ at every admissible degree, proving the eight inequivalences.

<a id="d7-quintic"></a>

### The seventh Dickson quintic kernel and its sign

For every odd $`m>7`$ with $`3\nmid m`$, put $`K=\mathbb F_{3^m}`$ and let $`P`$ be its nonzero squares. Write $`D_s=f_s(P)`$, where $`f_s(y)=y^7-sy^5-y^3-sy`$ for $`s=\pm1`$. Then there is no affine equivalence $`D_+\to D_-`$. The affine stabilizer of each set consists precisely of the $`m`$ powers of Frobenius. This is the sign comparison in Ding–Pott–Wang's Conjecture 1. Their finite comparisons at degrees five and seven precede the range considered here. [Original conjecture and definition](https://arxiv.org/abs/1305.1831)

#### Quintic kernel

In ordinary Moore coordinates $`z_i(x)=x^{3^i}`$, take the graded ring $`R=K[z_0,\ldots,z_{m-1}]/(z_i^3:0\le i<m)`$ with cyclic indices. The skew sign $`\sigma_s`$ equals one on $`D_s`$, minus one on $`-D_s`$ and zero at zero. Its signed moment functional in degree $`m`$ descends to $`R_m`$ because all lower-degree moments vanish, whereas $`z_i^3`$ evaluates as one linear factor. Let $`K_5(D_s)\subseteq R_5`$ be the left nullspace of its multiplication pairing against $`R_{m-5}`$. The lower-degree moment theorem and uniqueness of the skew center ensure that an affine equivalence between the normalized sets induces a linear equivalence of their quintic kernels. [Signed-degree theorem](#signed-degree) · [Skew centers and exact carries](#paley-d7)

**Quintic theorem.** For every admissible $`m`$ above, a basis of $`K_5(D_s)`$ consists of the $`m`$ monomials $`A_i=z_i^2 z_{i+1}z_{i+2}^2`$.

Use the seven-state matrices $`B_e(a,b)=[y^{1+3b-a}]f_s(y)^e`$ for $`e=0,1,2`$ and $`0\le a,b\le6`$. The signed moment of a word of digits $`d`$ of weight $`m`$ without overflow is the negative trace of $`\prod_i B_{d_i}`$. The unique cyclic carries lie in $`0,\ldots,6`$. Give the states levels $`(-2,-1,-2,-1,0,-1,0)`$. Each edge increases level by at most $`e-1`$ and every edge on a contributing closed path must attain its bound. Restrict the matrices to such edges. An exponent increment causing overflow gives zero by the signed-degree theorem. All products below use these conventions. [Carry and level arguments](#d7-quartic)

For each of the $`3^3`$ local tester subwords, the three-matrix product after adding the exponents 212 is zero. Thus each $`A_i`$ is in the kernel. The $`A_i`$ are distinct monomials and independent. Subtract their multiples from a proposed additional kernel element to make all their coefficients zero.

#### Reduction of the remaining quintics

We adapt the exact isolation procedure for the seventh Dickson quartic theorem to weight five. A guard of length $`L\ge5`$ uses testers of weight $`L+2`$ whose matrix products span every matrix unit from a minimum-level state $`a\in\{0,2\}`$ to a maximum-level state $`c\in\{4,6\}`$. A single positive exponent inside a guard requires a level increase greater than two, so is killed. At length five the four-dimensional span is checked directly. A prefix of digit ones extends its length since $`B_1`$ acts invertibly on the two minimum-level states.

At one side of the guard take intervals of length at most ten maintaining a prescribed maximum-level starting row. At the other side take intervals of length at most nine maintaining a prescribed minimum-level ending column. Between these put one interval of length at most eleven using the $`(c,a)`$ matrix entry. For a target subword of weight $`r`$ and length $`w`$, the two side intervals use tester weight $`w-r`$. The central one uses weight $`w-r-2`$. Local row reduction asks whether a tester can give the specified row, column or entry on the particular target word and zero on the alternatives. Grading restricts the side competitors to weights from $`\max(0,r-2)`$ through $`r`$ and the central competitors to weight exactly $`r`$. For the normalized quintic a weight-five competitor 212 supported wholly inside the interval may be omitted in either orientation. Multiplication of the interval testers and the guard then isolates the chosen coefficient globally. The tester weights sum to $`m-5`$. The full row and column prescription and word-indexing conventions are detailed in the original quartic argument. The present verifier independently builds all its quintic local matrices. [Quartic tiling proof](#d7-quartic) · [Quintic verifier](check.py)

In cyclic order, the positive digits are $`(1,2,2),(2,1,1,1)`$ or $`(1,1,1,1,1)`$ up to rotation. Write down each successive gap of zeros. We first cap each gap $`g\ge12`$ to its representative $`12,\ldots,17`$ modulo six. A successful tiling lifts to any larger gap of the same residue. A gap of 12 zeros meets a tile boundary, since every non-guard tile has length at most eleven. Lengthen the guard if it occupies the gap. Otherwise insert six unmarked sites at a boundary as a side tile preserving its state. All four choices of boundary state admit an interval of six zeros, verified explicitly. This also works at a boundary of the central interval by choosing its corresponding side. The initial cap preserves admissibility whenever any gap actually shortens.

There is a second cap at $`18,\ldots,23`$ for large gaps. For a pattern failing at the first cap, independently add zero or six to every gap between 12 and 17 and rerun the test. This enumerates every pattern failing at the second cap, up to rotations. In particular any original tiling missed at both caps has such a representative. For both signs the largest degree among remaining capped patterns is 29. Among them, any pattern with a gap at least 18 has a unique such gap. On deleting this gap and starting at the next positive digit, only 32 distinct linear words occur, of lengths at most seven. Thus at every $`m\ge31`$ each remaining monomial has one of those 32 short supports, up to cyclic translation.

#### Removing the 32 short supports

Put a single guard on the complement of a window of length $`w`$. Any exponents outside the window are killed. For a local tester of weight $`w-7`$, the full moment ranges, up to sign, over the four entries $`(c,a)`$ as one prescribes the exterior matrix unit. Restrict the columns to the still possible translates lying wholly inside the window. A coordinate unit in the row space eliminates its entire translation class, after which the certified zero columns can be removed and row reduction repeated.

For $`m\ge31`$ this calculation at window lengths $`7,8,9,10`$ successively leaves 32, 27, 4 and 0 of the 32 classes for each sign. A window of length at most ten cannot see both ends of the exterior gap in a wrapped support: the interior span is at most seven and the complementary gap has length at least $`m-7\ge24`$. Equivalently the possible columns in the window are precisely the ordinary translations of these 32 linear words that fit. Thus a circle of length 37 represents the same local calculation for every $`m\ge31`$.

For each smaller admissible $`m`$, apply the same test to its actual residual orbits with an exterior guard of length at least five and windows of length at most twelve. The following exact finite ranks finish the proof. Every row is a cyclic trace with a tester of weight $`m-5`$. The program chooses rows with a fixed seed and accepts only a full rank over $`\mathbb F_3`$. Scalar extension preserves rank. At degree 29 the windows already eliminated every column.

At degrees 11, 13, 17, 19, 23, 25, 29 the respective full column ranks are 2266, 4992, 2856, 2223, 69, 5, 0.

All normalized kernel coefficients therefore vanish, proving the quintic theorem.

#### Recovering the Moore lines

For $`i\ne j`$ the greatest common divisor of $`A_i`$ and $`A_j`$ has degree at most two. This follows by checking cyclic distances one and two, with all other distinct supports disjoint. Their least common multiple consequently has degree at least eight. No degree-six monomial can then occur both in $`gA_i`$ and $`gA_j`$ for a linear form $`g`$, even before cube truncation. It follows that $`g`$ annihilates a nonzero combination of the $`A_i`$ exactly when it annihilates at least one of them. For $`A_i`$ this condition is $`g\in U_i=\mathrm{span}_K(z_i,z_{i+2})`$, since precisely its two squared variables overflow on multiplication.

The maximal linear spaces in $`\bigcup_i U_i`$ are the $`U_i`$. Indeed, a subspace contained in this union but in no single $`U_i`$ would be covered by $`m`$ proper subspaces. Each has at most a fraction $`1/|K|`$ of its elements and $`m<3^m`$. Distinct $`U_i`$ intersect nontrivially exactly when they share one endpoint; their nonzero intersections are precisely the coordinate lines. Thus a linear equivalence between the two kernels preserves the collection of Moore lines. The pullback of $`z_0`$ forces its expression to be $`x\mapsto cx^{3^j}`$ for some $`c\in K^\times`$. Frobenius preserves both sets, leaving only $`c`$ to consider.

#### Three signed moments

Set $`H=(3^m-1)/2`$ and $`M_s(e)=\sum_x\sigma_s(x)x^e`$. The unsigned trace entries, whose negatives are $`M_s(e)`$, are

- At exponent $`H`$ (all ones), the two traces in positive, negative order are 1 and 2.
- At exponent $`H+2`$ (02 then ones), the two traces in positive, negative order are 2 and 1.
- At exponent $`H+20`$ (0202 then ones), the two traces in positive, negative order are 1 and 1.

Exact matrix multiplication gives the table for $`m=11,13`$. The identity $`B_1^8=B_1^2`$ extends it by six sites, covering all admissible degrees. If $`D_-=cD_+`$, then $`M_-(e)=c^e M_+(e)`$. The first value forces $`c^H=-1`$ and the second forces $`c^2=1`$. Together these give $`c^{H+20}=-1`$, contradicting the last value. For a scalar preserving either set the first two rows give $`c^H=c^2=1`$, and $`H`$ is odd, so $`c=1`$. This proves the claimed inequivalence and stabilizers.

<a id="rt-quartic"></a>

### The Ree–Tits quartic kernel separates the signs

For every odd $`m>7`$ the Ree–Tits difference sets $`\mathrm{RT}(1)`$ and $`\mathrm{RT}(-1)`$ in Ding, Wang and Xiang's Conjecture 4.3 are inequivalent under affine automorphisms of the additive group of $`K=\mathbb F_{3^m}`$. The direct comparisons above cover $`m=9,11`$. The uniform proof below starts at $`m=13`$. Together with the Paley and Ding–Yuan comparisons this proves all ten pairwise inequivalences in the five-family conjecture. [Original statement](https://arxiv.org/pdf/math/0609586) · [Paley comparisons](#paley-rt) · [Ding–Yuan comparisons](#dy-quartic) · [Small-degree stabilizers](#degree-fifteen)

Write $`t=(m+1)/2`$, $`\alpha=3^t`$, and $`z_i(x)=x^{\alpha^i}`$ with indices modulo $`m`$. These form a basis over $`K`$ of the ternary linear forms after scalar extension. Cubing acts by a shift of two positions. The two sets are the images of the nonzero squares under the permutations $`y\mapsto y^{2\alpha+3}+s y^\alpha-y`$, for signs $`s=\pm1`$. Skew-center uniqueness reduces an affine equivalence to an invertible ternary linear map. For its sign function $`\sigma`$ and the reduced graded ring $`R=K[z_i]/(z_i^3)`$, put

```math
F(W)=\sum_{x\in K}\sigma(x)W(x),\qquad K_4=\{G\in R_4:F(GT)=0\ \text{for every }T\in R_{m-4}\}.
```

Every signed moment below degree $`m`$ vanishes, so $`F`$ gives a well-defined functional on $`R_m`$ and the space $`K_4`$ transforms under every linear equivalence. All matrix arithmetic in what follows is over characteristic three. [Signed-degree theorem](#signed-degree) · [Skew-center argument](#paley-d7)

#### Three-state formula

Let $`N`$ be the three by three matrix with ones just above its diagonal. Set $`B_0=N^\mathsf T`$, $`B_1=\mathrm{diag}(-1,s,1)`$ and $`B_2=sN`$. For every monomial of degree $`m`$ with digits $`e_i\le2`$,

```math
F\Big(\prod_i z_i^{e_i}\Big)=-\mathrm{tr}\big(B_{e_0}\cdots B_{e_{m-1}}\big).
```

The original carry formula follows by substituting the Ree–Tits permutation into the finite-field power sum, expanding the three terms at each Frobenius position, and recording the unique cyclic carries at every digit. To verify the smaller formula, retain only tight transitions in the full carry matrices. An edge labelled $`d`$ has level increase at most $`d-1`$. Equality in the sum around each contributing closed walk forces equality at every edge. Removing transitions between distinct strongly connected components leaves thirteen states. The verifier computes and checks the levels directly. Let $`C_e`$ be the three resulting thirteen-state matrices. Form $`C_e\oplus B_e`$, and span the unital algebra generated by all products of two such matrices. Its dimension for each sign is 53. On multiplying every computed basis element by each one-letter matrix, the traces of the two blocks agree. This tests a linear functional on a spanning set for every odd word, so proves the claimed formula. A digit greater than two has zero moment. [Detailed original carry derivation](#paley-rt) · [Uniform verifier](check.py)

#### Squares as insertions between sites

Let $`X=E_{02}`$ in states $`0,1,2`$ and set $`B_d=0`$ for $`d>2`$. Direct multiplication gives $`X^2=0`$ and $`B_{d+2}=s(XB_d+B_dX)`$ for every $`d\ge0`$. Define the nondegenerate quadratic forms

```math
Q_i=\sum_{j=0}^{m-1}(-1)^j z_{i+j}^2.
```

They satisfy $`Q_i+Q_{i+1}=2z_i^2`$. In a degree-$`m`$ trace, multiplying by $`Q_i`$ inserts $`2sX`$ just before position $`i`$ in the product for the remaining monomial. In the alternating sum each interior insertion occurs with opposite signs from its two neighboring digits. The two endpoint terms occur with the same sign because $`m`$ is odd, and cyclic invariance of trace puts both at position $`i`$. The rule may be applied a second time. At an already inserted $`X`$, sliding the telescoping term yields two adjacent copies of $`X`$, so both terms there vanish. In particular $`Q_i^2\in K_4`$. We call an insertion immediately before a site a bond and give it weight two.

Any degree-four polynomial can be expanded using singleton factors $`z_i`$ and bonds $`Q_i`$ by substituting $`2z_i^2=Q_i+Q_{i+1}`$. Terms with four distinct singleton sites keep their original coefficients. For fixed distinct singleton indices $`a,b`$, the physical sector with those singletons has basis $`z_a z_b z_c^2`$ for $`c\notin\{a,b\}`$. It also has basis

```math
z_a z_b Q_c,\qquad c\notin\{a,b\}.
```

Indeed all the latter products lie in this sector, and the full set of $`Q_c`$ products spans it by substitution. A bond on a singleton can be moved forward with a minus sign since $`z_i(Q_i+Q_{i+1})=0`$. Repeating across any run of singletons therefore removes positions $`a,b`$. The remaining $`m-2`$ vectors span a space of dimension $`m-2`$. Terms with two bonds stay entirely in the pure square-pair sector, and coincident bonds may be dropped when evaluating moments because $`Q_i^2\in K_4`$.

#### Two forbidden types of coefficient

At every odd $`m\ge13`$, every $`G\in K_4`$ has zero coefficient on every four-distinct monomial and on every $`z_a z_b z_c^2`$ with $`a,b,c`$ distinct and cyclic distance $`\mathrm{dist}(a,b)>2`$. We establish this by isolating normalized monomials with testers. The column types to isolate are four singleton sites or two far singleton sites and a bond at a third site. For the second type, zero normalized coordinates imply zero physical coordinates by the basis result.

An unmarked gap of length $`L\ge2`$ can carry the tester word $`1^{L-2}22`$. Its matrix is $`(-1)^{L-2} X`$, because $`B_2^2=X`$ and $`B_1 X=-X`$. Any added singleton or bond in that gap forces a level rise greater than two and gives zero. Between these guards an active window begins in state two and must exit in state zero. To isolate $`r`$ marks counted with their weights in a window of length $`w`$, use every tester of weight $`w-r-2`$. Other total mark weights cannot traverse that window. For each normalized assignment of singleton and bond positions of weight $`r`$, compute the $`(2,0)`$ entry of the product, inserting $`X`$ immediately before each marked bond's site and increasing the relevant digits for singletons. The factors $`2s`$ originally attached to bonds rescale each column by a unit and do not affect isolation.

Form a matrix with these assignments as columns and the testers as rows. Each coordinate unit in its row space isolates the corresponding assignment. The implementation detects the units by reduced row echelon form. A collection of active windows isolating all marks, separated by guards, therefore isolates the whole cyclic assignment. The two excess degrees in each guard compensate the two missing degrees in each active window, so the resulting global tester has weight $`m-4`$.

The verifier uses windows of length at most 12. In enumerating cycles, clip any empty gap of length at least 16 to 16 or 17, preserving parity. If a clipped pattern has an isolating tiling, its long gap cannot fit inside one active window. A guard in that gap can be extended to restore the original length. The process preserves whether two singleton sites are at cyclic distance greater than two. Enumerate $`(1,1,1,1)`$ up to rotation of the gaps and $`(2,1,1)`$ starting at its unique bond. The exact program checks 15,695 compressed configurations in odd degrees at least nine. For each sign, the only failures were 28 configurations at degree nine and 57 at degree eleven. All failed configurations have gaps below 16, so none can represent a larger degree. This proves the two forbidden-coefficient assertions. [Finite row-space and cyclic covering verifier](check.py)

#### The nonsingular quadratic forms recover the coordinate axes

Let $`Q(z)=z^\mathsf T A z`$ have symmetric matrix $`A`$ over $`K`$, and suppose $`Q^2\in K_4`$. If $`a,b`$ are a far pair and $`A_{ab}\ne0`$, apply the two coefficient identities just proved. For distinct $`c,d`$ outside $`\{a,b\}`$, the coefficient of $`z_a z_b z_c z_d`$ gives

```math
A_{cd}=-(A_{ac}A_{bd}+A_{ad}A_{bc})/A_{ab}.
```

For $`c=d`$, the coefficient of $`z_a z_b z_c^2`$ gives $`A_{cc}A_{ab}=A_{ac}A_{bc}`$, which is the same formula since $`-2=1`$. These calculations hold in the cube-truncated ring because neither coefficient contains a cube. The submatrix outside rows and columns $`a,b`$ is therefore a sum of two rank-one matrices. Adding two rows and two columns raises rank by at most four. Thus if $`Q`$ is nonsingular, $`A_{ab}=0`$ for every far pair since $`m>6`$.

Suppose a ternary linear map $`L`$ takes one Ree–Tits set to another. Put $`l_i=z_i\circ L`$, so their coefficient vectors are cyclic translates with Frobenius applied to coefficients. Each pulled-back $`Q_i(L)`$ is nonsingular and its square lies in the other kernel. Every matrix $`Q_i(L)`$ consequently has zero entries at cyclic distances exceeding two. The relation $`Q_i(L)+Q_{i+1}(L)=2l_i^2`$ gives the same conclusion for the rank-one matrix of $`l_i^2`$. Its support is therefore contained in three consecutive sites. Indeed, all support sites have pairwise cyclic distance at most two, which in a cycle of length at least 13 confines them to such an interval.

Let $`d\le2`$ be the least width of an interval supporting $`l_0`$. If $`d>0`$, its two extreme coefficients are nonzero. In $`Q_0(L)=\sum_i(-1)^i l_i^2`$, every entry $`(j,j+d)`$ is nonzero because exactly one translated interval contains both its endpoints and it contributes their nonzero product. Choose the two pairs $`(0,d)`$ and $`(6,6+d)`$. All four cross-pair distances exceed two for $`m\ge13`$, so the associated entries of $`A`$ are zero. The four-distinct coefficient of $`Q_0(L)^2`$ at these sites is then a nonzero multiple of $`A_{0d}A_{6,6+d}`$, contradicting its vanishing. Thus $`d=0`$. The only possible map has the form $`x\mapsto c x^{3^j}`$, $`c\in K^\times`$.

#### Distinguishing the signs

The univariate permutations have coefficients in $`\mathbb F_3`$, so all Frobenius powers preserve each set. The signed moment on the digit word $`02\,1^{m-2}`$ has trace $`s(s+1)`$ from the displayed three matrices, because $`m-2`$ is odd. It is nonzero for $`s=1`$ and zero for $`s=-1`$. A scalar substitution multiplies a monomial moment by a nonzero factor and cannot exchange these signs.

For inequivalence the last step only needs the vanishing distinction on $`02\,1^{m-2}`$. In degree nine and eleven the direct counts above distinguish the two signs. This exhausts the ten pairs in the first conjecture and the twenty-one in the second with their stated degree hypotheses.
