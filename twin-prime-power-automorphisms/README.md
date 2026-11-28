STATUS: PROVED

# Automorphisms of the classical twin-prime-power Hadamard designs

For all odd prime powers $q=p^e$ and $s=q+2=r^f$ with $q>3$, the full automorphism group of the classical twin-prime-power design consists exactly of the coordinate permutations
$$
(x,y)\longmapsto (a+cx^{p^i},\ b+dy^{r^j}),\qquad \chi_q(c)=\chi_s(d).
$$
Here $c,d$ are nonzero, $a,b$ range over their respective fields, and $\chi_q,\chi_s$ are their quadratic characters. Write $\Gamma$ for this group. Its order is $qs(q-1)(s-1)ef/2$. The bordered Hadamard matrix has signed automorphism group $C_2\times\Gamma$, with the extra factor given by simultaneous negation of all row and column signs. For every $q\ge3$, the full multiplier group is the subgroup of $\Gamma$ fixing $(0,0)$.

The pair $(3,5)$ is a known exception to the proposed design and matrix formulas. Here the design is the binary projective point–hyperplane design with automorphism group $\mathrm{GL}_4(2)$ of order 20,160. The order-16 Sylvester matrix has signed automorphism group of order 10,321,920. Its row and column permutations and signs are specified below. The multipliers are exactly $1,2,4,8$ modulo 15.

Ó Catháin and Stafford formulated Conjecture 1 in 2010 and computed all nine matrix groups in their table, from order 36 through 900. Its simultaneous-sign generator and group order concern the bordered matrix, as their 2009 preprint explicitly states. In 2013 Ó Catháin distinguished the design, matrix and multiplier assertions in Problem 41. The formulas printed without a lower bound on $q$ require the first-pair exception just described. [2010 journal paper, Conjecture 1](https://doi.org/10.1007/s12095-010-0030-2) · [2009 Galway preprint, Research Problem 1](https://maths.nuigalway.ie/research/Preprints/2009/IRL-GLWY-2009-003.pdf#page=10) · [2013 journal paper, Problem 41](https://doi.org/10.37236/2277)

The full classification has a written proof using published group-classification theorems. Its verification status is **exact check, not lean checked yet**. The verifier reproduces the coordinate tests for all nine parameter pairs and can count the full groups at matrix orders 16, 36 and 64. Two auxiliary lemmas are Lean checked. [Exact verifier](check.py) · [Lean certificates](Proof.lean)

## Definitions and theorem

Let $q=p^e$ and $s=q+2=r^f$ be powers of odd primes. Their characteristics are distinct since $\gcd(q,s)=1$. Write $X=\mathbb F_q\times\mathbb F_s$ as an additive group. Write $\chi_t$ for the quadratic character of $\mathbb F_t$, extended by zero at zero. Put

$$
D=\{(x,0):x\in\mathbb F_q\}\ \cup\
\{(x,y):\chi_q(x)\chi_s(y)=1\}.
$$

In $\Delta$ the points are $X$ and the blocks are $B_{a,b}=D+(a,b)$. A design automorphism permutes the points and carries the block family to itself. A multiplier is an automorphism of the additive group taking $D$ to a translate. Anti-automorphisms of this abelian group are also automorphisms. A signed-matrix automorphism is a pair of signed permutation matrices $(P,Q)$ with $PHQ^{\mathsf T}=H$. These definitions preserve the two sides of the incidence matrix.

The classical construction gives a symmetric design of parameters $v=qs,\ k=(v-1)/2,\ \lambda=(v-3)/4$. In particular distinct blocks have distinct incidence vectors. The normalized matrix $H$ borders $2M-J$ by a row and column of ones, where $M$ is the point-by-block incidence matrix. Signed permutation equivalence preserves the matrix automorphism group up to isomorphism. [Original construction and conventions](https://maths.nuigalway.ie/~padraig/Docs/OCathainStafford.pdf)

Let $\Gamma$ consist of the maps $(x,y)\mapsto(a+cx^{p^i},b+dy^{r^j})$, where $c,d\ne0$, $\chi_q(c)=\chi_s(d)$, and $0\le i<e,0\le j<f$. The theorem is that for $q>3$, $\operatorname{Aut}(\Delta)=\Gamma$ and $\operatorname{Aut}(H)\cong C_2\times\Gamma$. For every $q\ge3$, the multiplier group is $\Gamma_{(0,0)}$. Translations permute the blocks, while Frobenius and matching scalar pairs preserve $D$. This already gives $\Gamma\le\operatorname{Aut}(\Delta)$ and $\Gamma_{(0,0)}$ inside the multiplier group.

## 1. An invariant partition

**Lemma.** For $q>3$, the full group $A=\operatorname{Aut}(\Delta)$ preserves a nontrivial partition of $X$.

The translations give a regular abelian subgroup of $A$. If $A$ were primitive but not doubly transitive, Wildon's Proposition 7.2, derived from Li's classification, would make the degree either a prime power or the order of a product of two or more groups of the same order. The latter degree is a proper power. Here $qs$ has two different prime factors. If $qs$ were an $h$-th power for some $h\ge2$, coprimality would give $q=a^h,\ s=b^h$ for odd integers $b>a\ge3$. Then $b^h-a^h>2$. Thus primitivity would imply double transitivity. [Wildon, Proposition 7.2](https://arxiv.org/pdf/1705.07502#page=17) · [Li's classification](https://doi.org/10.1112/S0024611503014266)

Kantor classifies the nontrivial symmetric designs with doubly transitive point action, up to complementation. The exceptional degree 11, the degree 176 design and the symplectic designs of even degree are excluded by the odd composite $v$. A projective point–hyperplane design over a field of order $t$ has $v=tk_0+1$, where $k_0$ is its hyperplane size. Because $k_0<v/2$, our smaller block size $k=(v-1)/2$ must equal $k_0$, so $t=2$.

For binary projective space, index points by nonzero binary vectors and hyperplanes by nonzero covectors. Incidence is precisely vanishing of the pairing, so the bordered matrix is the character table $((-1)^{u\cdot v})$ on all binary vectors, including zero. It is a cocyclic Hadamard matrix since this bilinear sign satisfies the cocycle identity. Ó Catháin and Stafford proved that a classical twin-prime-power Hadamard matrix is cocyclic only at order 16. Here $(q+1)^2>16$, contradicting double transitivity. [Kantor's classification](https://darkwing.uoregon.edu/~kantor/PAPERS/Classif2-TraSymDes.pdf) · [Ó Catháin–Stafford, Theorem 18](https://maths.nuigalway.ie/~padraig/Docs/OCathainStafford.pdf#page=10)

**Lemma.** Every $A$-invariant nontrivial partition is one of the horizontal or vertical coordinate partitions.

Its part $U$ containing zero is a subgroup of $X$. For each $u\in U$ the translate $U+u$ is the part containing $u$, so equals $U$. All other parts are its cosets. The two coprime Sylow factors of $X$ give $U=U_q\times U_s$, for example by applying integer multiples which project to each coordinate. Every matching scalar pair fixes zero and hence $U$. Each nonzero scalar from either field occurs in such a pair, so each component of $U$ is invariant under all scalars of its field. It is either zero or the whole field. Nontriviality leaves the two asserted choices. In particular the entire group preserves at least one of these two partitions.

## 2. Recover the other partition from incidence

**Lemma.** If $q>3$, every design automorphism group preserving one coordinate partition preserves both.

Call the subsets at a fixed $y$ horizontal, and those at a fixed $x$ vertical. In a block with center $(a,b)$, the horizontal fiber at $b$ is full. Other horizontal sections have size $(q-1)/2$. The vertical fiber at $a$ contributes just $(a,b)$. Other vertical sections have size $1+(s-1)/2$.

If the vertical partition is preserved, these sizes identify the center of every block as a point of the design. A pair of distinct centers are incident with one another's blocks in both directions precisely when their $y$'s agree. Two distinct centers on a vertical fiber have neither incidence. Off both axes, reversing a difference multiplies its character product by $\chi_q(-1)\chi_s(-1)=-1$, since $q,s$ have opposite classes modulo four. Mutual incidence therefore recovers the horizontal equivalence relation on distinct points.

If the horizontal partition is preserved, associate each block with the unique horizontal fiber it contains. For two points $(x,y),(x',y')$ with $y\ne y'$, compare the sets of incident blocks in a third such class indexed by $b\ne y,y'$. Indexed by the first coordinate of the centers, these two sets are

$$
\{a:\chi_q(x-a)=\chi_s(y-b)\},\qquad
\{a:\chi_q(x'-a)=\chi_s(y'-b)\}.
$$

Every nonzero quadratic-character class of $\mathbb F_q$ has field sum zero. Its subgroup of square multipliers contains some $u\ne1$ since $q>3$. Multiplying a class by $u$ preserves it, forcing its sum to vanish. Both sets of centers in the display therefore have sums $(q-1)x/2$ and $(q-1)x'/2$, interpreted as adding the coordinate $(q-1)/2$ times. That integer is nonzero in the field. Equality of the two neighborhoods forces $x=x'$.

Conversely, for $y\ne y'$,
$\sum_b\chi_s(y-b)\chi_s(y'-b)=-1$. Indeed, for $b\ne y'$ the product equals $\chi_s((y-b)/(y'-b))$, and this quotient runs through the field except 1. Removing $b=y,y'$, the two signs agree at exactly $(s-3)/2>0$ levels. Thus if $x=x'$ the two neighborhoods agree at some third level. Distinct points within one horizontal fiber have different $x$ already. This characterizes the vertical partition inside the incidence structure equipped with its horizontal partition.

## 3. Describe every point permutation

**Lemma.** An automorphism preserving both coordinate partitions belongs to $\Gamma$.

The point action has the form $(x,y)\mapsto(F(x),G(y))$ for permutations of the two fields, since a point is the unique intersection of its two fibers. The full horizontal and singleton vertical sections identify the image of $B_{a,b}$ as $B_{F(a),G(b)}$. For $x\ne a$ and $y\ne b$, preservation of incidence says

$$
\chi_q(x-a)=\chi_s(y-b)
\quad\Longleftrightarrow\quad
\chi_q(F(x)-F(a))=\chi_s(G(y)-G(b)).
$$

For signs taking values in $\{1,-1\}$, their equality determines their product. Hence the ratios of the image sign to the original sign are identical in the two coordinates, for every choice of independent ordered pairs. They must have one common value. In particular $c=F(1)-F(0)$ and $d=G(1)-G(0)$ have matching character.

The two normalized maps $h(x)=(F(x)-F(0))/c$ and $j(y)=(G(y)-G(0))/d$ fix 0 and 1 and preserve the quadratic character of every ordered difference. Carlitz's theorem makes each a Frobenius power. For this direct application of Bruen–Levinger's Theorem 1 take their subgroup $K$ to be the nonzero squares. The permitted exponents include every Frobenius power over a field of odd characteristic. This proves the lemma and hence the design group equality. The translations, scalars and distinct Frobenius powers have unique such representations, giving $|\Gamma|=qs(q-1)(s-1)ef/2$. [Bruen–Levinger, Theorem 1 and attribution to Carlitz and McConnel](https://doi.org/10.4153/CJM-1973-113-4)

Any multiplier induces a design automorphism fixing zero, so the origin stabilizer gives the reverse inclusion for multipliers when $q>3$. There is also a direct argument valid at $q=3$. If an additive automorphism sends $D$ to a translate, it splits as $(F,G)$ on the two Sylow factors. It fixes zero, and the unique full horizontal and singleton vertical sections force the translate's center to be zero. Thus it induces the same off-axis sign condition by translation. The normalization above again gives the stated semilinear multiplier group.

## 4. The signed matrix group

**Lemma.** For $q>3$ all signed automorphisms of $H$ fix its distinguished row and column as indices.

Translations act transitively on the other rows and fix the border. If the full row action moved the border, it would be transitive, with transitive point stabilizer on the other rows. It would therefore be doubly transitive. In the nonaffine case Ito's classification for Hadamard matrices gives order 12, order 36, or a row count one more than a prime power. The last case would make $qs$ a prime power. In the affine case the even degree is a power of two, for which the twin-prime-power orders are 16 and 64 by the original authors' Corollary 17. The only remaining candidates here are orders 36 and 64. The signed group orders from their Table 1, independently recomputed in the verifier, are 840 and 6048 respectively. Neither group order is divisible by the corresponding row count. Thus neither acts transitively. Simultaneously negating both coordinates of point and block indices interchanges the core and its transpose, so the same argument fixes the border column. [Ó Catháin–Stafford, Theorem 13, Corollary 17 and Table 1](https://maths.nuigalway.ie/~padraig/Docs/OCathainStafford.pdf)

Since the border column consists of ones, every row sign equals the sign on that column. The border row gives the same common sign on every column. Removing the central simultaneous sign change leaves ordinary permutations preserving the core incidence matrix, precisely the design group. This proves $\operatorname{Aut}(H)\cong C_2\times\Gamma$.

## 5. The first pair

For $q=3,s=5$ the design is the binary projective point–hyperplane design on 15 points and its bordered matrix is the order-16 Sylvester matrix. Its design automorphism group is $\mathrm{GL}_4(2)$, of order $(16-1)(16-2)(16-4)(16-8)=20160$. The proposed design group here has order just $60$. The multiplier group nevertheless has the four elements prescribed by the general formula. [Ó Catháin's equivalence at order 15](https://doi.org/10.37236/2277) · [The Sylvester identification](https://doi.org/10.1007/s12095-010-0030-2)

The verifier independently identifies the small difference set with the Singer set. For a root $z$ of $X^4+X+1$ in the field of 16 elements, the exponents $j$ with $\operatorname{Tr}(z^j)=0$ are exactly $0,1,2,4,5,8,10$ modulo 15. Translation by $b$ gives the nonzero solutions of $\operatorname{Tr}(z^{-b}x)=0$, and these 15 distinct hyperplanes give the binary projective design.

For completeness, write the Sylvester entries as $(-1)^{x\cdot y}$ with $x,y\in\mathbb F_2^4$. A signed automorphism with row and column permutations $R,C$ preserves the product of the four entries at indices $(x,y),(x,0),(0,y),(0,0)$. Thus
$(R(x)-R(0))\cdot(C(y)-C(0))=x\cdot y$.
Nondegeneracy and bijectivity force both centered permutations to be linear, with matrices $P,P^{-\mathsf T}$. Conversely all such pairs, with arbitrary choices for $R(0),C(0)$, preserve the matrix after compensating the linear and constant signs in the dot product. For $R(x)=u+Px$ and $C(y)=v+P^{-\mathsf T}y$, the row signs are $\epsilon(-1)^{(Px)\cdot v}$ and the column signs are $\epsilon(-1)^{u\cdot P^{-\mathsf T}y+u\cdot v}$ with $\epsilon\in\{1,-1\}$. These are precisely the two possible choices. The signed group has order $2\cdot16^2\cdot20160=10321920$.

The optional finite graph computation colors the two sides of each incidence graph separately. To check the signed group, replace each matrix row and column by a positive and a negative copy and join two copies exactly when their sign product is the corresponding matrix entry. On each side the two copies of a single index are the unique pair with disjoint neighborhoods, since different Hadamard rows or columns agree in exactly half their entries. Every color-preserving graph automorphism therefore corresponds to one signed matrix automorphism and conversely. [Standalone reproduction](check.py)

## Verification and prior work

From the repository root, run the coordinate and multiplier checks with Python 3. To reproduce the full small-order group counts as well, install the pinned graph library and pass the indicated flag.

~~~text
python twin-prime-power-automorphisms/check.py
python -m pip install igraph==0.11.9
python twin-prime-power-automorphisms/check.py --groups
~~~

Run `lake build` from the repository root with the pinned Lean and Mathlib environment. The Lean file verifies that the sign changes agree in both coordinates and that a nonzero field cardinality recovers the common translation from the sum of a class. Both axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

On November 28, 2026 UTC, the search covered both conjecture statements, their indexed citations, and equivalent descriptions via twin-prime-power designs, Jacobi arrays and difference-set multipliers. Ding, Wang and Xiang proved an inequivalence theorem for generalized twin-prime-power difference sets. Their argument already splits additive-group automorphisms across the two field factors. The design-group argument here starts from arbitrary incidence-preserving point permutations. The search found no earlier determination of all three groups in the full range. [Ding, Wang and Xiang, Theorem 5.4](https://arxiv.org/pdf/math/0609586#page=10) · [Ó Catháin on doubly transitive actions](https://doi.org/10.1016/j.jcta.2012.02.011)
