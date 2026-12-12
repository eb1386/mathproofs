STATUS: PROVED

# Two covers of the same bent components

Two ten-bit maps have 682 bent components each. In one, five five-dimensional binary spaces of bent components can coexist without sharing a nonzero member. In the other, even three are impossible. Both maps have a second projective cover of exactly the same components as the multiplication projections.

## Statement

Let $q=2^p$ for odd $p\ge3$, $L=\mathbb F_q$, $K=\mathbb F_{q^2}$, $g\in K^\times$ a noncube and $1\le k<2p$ with $\gcd(k,2p)=1$. Work with

$$F(x)=(x^{q+1},\operatorname{Tr}_{K/L}(g x^{1+2^k})).$$

A pair $(a,b)\in L^2$ specifies a Boolean component by multiplying the two outputs by $a,b$ respectively and taking the absolute trace of the sum. Call a binary subspace of masks a bent space when all its nonzero masks give bent components.

There are at least $3q-1$ distinct bent spaces of dimension $p$. The [multiplication projections](../norm-cover/README.md) and a second family each cover every nonzero bent mask with the same multiplicity of one or three. The two families have no member in common. A third family forms a dual hyperoval, meaning that it spans the ambient space, any two members share exactly one nonzero vector, and no three do. Its points are exactly the singly covered masks with $b\ne0$.

For $p=5$ and $k=1,9$ there are exactly 188 bent spaces of dimension five. There are 310 largest pairwise disjoint packings, each of size five. For $k=3,7$ there are 157 spaces, and the largest packings are the 1830 disjoint pairs. Disjointness is always outside zero. At $p=3$ there are 44 spaces with 224 largest packings of size three.

## Context

[Emanuele Bellini, arXiv 2611.18358, §VII, Conjecture 19](https://arxiv.org/html/2611.18358v1#S7) concerns a classification of ten-bit APN functions. The unrestricted conjecture remains open. Here the maps belong to a known family associated with [Carlet's construction](https://doi.org/10.1007/s10623-010-9468-7). The subject is the geometry within their bent components. For background see [Dempwolff and Kantor on dual hyperovals](https://pages.uoregon.edu/kantor/PAPERS/OrthDHO.pdf) and [Kaleyski, §4.3 on the complementary non-bent sets](https://link.springer.com/article/10.1007/s12095-021-00541-8). No claim is made that the dual hyperoval has a previously unknown isomorphism type.

## Verification

Run `python check.py` in this folder. The exact verifier computes binary polar ranks for all norm-one noncubes in six and ten bits, enumerates spaces and counts packings. It also checks the incidence formulas at every admissible exponent for $p=3,5,7,9$. The larger cases test the three constructions without a census of other spaces.

The full result is **not lean checked yet**. Run `lake build` at the repository root. The eight reported theorems use only propext, Classical.choice and Quot.sound. Lean proves the reciprocal line transform and its inverse, the normalized characteristic equation, the trace identities and membership at the label obtained from a pair of roots. The parity argument, exclusion of the fourth label and global counts are written proofs. The finite census uses the executable verifier.

## Proof

Let $p\ge3$ be odd, $q=2^p$, $L=\mathbb F_q$, $s(x)=x^{2^k}$ with $1\le k<2p$ and $\gcd(k,2p)=1$, $t=s^{-1}$ on $L$. We use the [multiplication projection theorem](../norm-cover/README.md) for the norm and trace family. We can arrange $N(g)=1$ by dividing $g$ by the unique square root of its norm in $L$. This rescales the second output by a nonzero field element and preserves the noncube condition.

Write $\operatorname{Tr}$ for the absolute trace on $L$. For each binary component with mask $(a,b)\in L^2$ set

$$H(y)=ay+bs(y)+t(by),\qquad Q(y)=\operatorname{Tr}(bys(y)).$$

Write $D_y$ for the original multiplication projections indexed by their projective labels, including the pure norm axis $D_0$. For each $c\in L$ define two spaces by testing each mask as follows.

$$R_c:\quad H(c)=\sqrt a,\quad \operatorname{Tr}(ac^2)=0.$$

$$J_c:\quad H(c)=\sqrt a,\quad Q(c)=0.$$

**Theorem.** There are at least $3q-1$ distinct binary $p$-spaces of bent masks together with zero. One family $D$ is the multiplication cover. Another $J$ has no space in common with $D$ and covers every mask with exactly the same multiplicity. On the shared masks the two induced projective line structures are related by the map
$$\{y,z,y+z\}\longmapsto \{\sqrt{yz},\sqrt{y(y+z)},\sqrt{z(y+z)}\}.$$
Use ordinary labels on the left and reciprocals of the displayed labels on the right to obtain binary projective lines. A third family $R$ is a binary dual hyperoval. Its $q$ members span the ambient space, every two meet in a single nonzero vector and no three have a common nonzero vector. Its point set outside zero comprises precisely the masks with $b\ne0$ covered just once by $D$. The only overlap of families $R$ and $J$ as collections of spaces is their common pure trace axis at index zero.

### Dimension and the diagonal of a symmetric form

For $c\ne0$, put $A=ac^2$ and $B=bcs(c)$. The characteristic equation $H(c)=\sqrt a$ becomes
$$A+\sqrt A=B+t(B).$$
Both linear maps in this equation have image the trace-zero hyperplane and kernel $\{0,1\}$. Since $\operatorname{Tr}(1)=1$, specifying $\operatorname{Tr}(A)=0$ selects exactly one $A$ per $B$. Specifying $\operatorname{Tr}(B)=0$ selects exactly one $B$ per $A$. This proves the two dimensions. At zero both spaces are $a=0$.

For $b\ne0$ the nonzero roots of $H$ are precisely the original labels of the mask. Indeed applying $t$ to the label equation in the first proof gives $H(y)=0$. Its nullity $d$ is at most two. The mask is bent if and only if $d=1$ or $2$, with multiplicity one or three, respectively. At $b=0$ every nonzero mask is bent and has its only incidence at $D_0$.

The form $B_H(x,y)=\operatorname{Tr}(xH(y))$ is symmetric by adjointness of $s,t$. Its diagonal is $\operatorname{Tr}(\sqrt a\, x)$, which vanishes on the radical. Thus there is a characteristic vector $c$ with $H(c)=\sqrt a$, and all solutions form its coset modulo the radical. For any such $c$,
$$\operatorname{Tr}(ac^2)=\operatorname{rank}(B_H)\pmod 2.$$
To see this, pass to the nondegenerate quotient. Split off an orthogonal unit line as long as a vector with diagonal value one exists. The rest is alternating and nondegenerate, so has even dimension by successive splitting of hyperbolic planes. The sum of the unit vectors is the characteristic vector, proving the parity identity.

It follows that $R$ selects exactly $d=1$ among nonzero masks and each appears twice. The statement also rules out $b=0$ since then $H$ is invertible.

### A two-root calculation

Let $H(y)=0$ with $b,y\ne0$, put $D=bys(y)$, and let $u=c/y$. Then $ay^2=D+t(D)$. Multiplication by $y$ shows that the characteristic equation holds precisely when
$$e=D(u+s(u))+\sqrt D\in\mathbb F_2.$$
Indeed the sum of this expression and its $t$-image vanishes. Also
$$\operatorname{Tr}(ac^2)=\operatorname{Tr}(\sqrt D(u+s(u)))=1+e\operatorname{Tr}(1/\sqrt D),\qquad Q(c+y)+Q(c)=e.$$
For the second equality on the right expand the polar of $Q$ to get $\operatorname{Tr}(D+D(u+s(u)))$.

For two distinct $R$ labels $c,c'$ a common mask must have $y=c+c'$ in its radical. It must have $e=1$ and $X=1/\sqrt D$ satisfies
$$X^2+X=u+s(u),\qquad \operatorname{Tr}(X)=1.$$
The right side of the quadratic has trace zero, so there are two solutions differing by one. Exactly one has trace one, and it is nonzero. This gives unique $D$, then $b$ and $a$. The calculation is reversible and also handles $u=0,1$. Both labels satisfy the same characteristic equation and parity. The two-incidence conclusion excludes a triple. Finally $R_0$ supplies the entire second axis and the images of $R_c$ on the first axis range over the hyperplanes $\operatorname{Tr}(ac^2)=0$. Together they span $L$. This proves the dual hyperoval assertion.

### The second projective geometry

At $b=0$, $a\ne0$ the characteristic equation gives $c=1/\sqrt a$ and $Q(c)=0$. At $b\ne0,d=1$ the characteristic parity forces $e=1$ and $Q$ distinguishes the two possible labels. Exactly one belongs to $J$.

For $d=2$, choose different nonzero roots $y,z$. Put $v=z/y$. Subtracting the equation at $y$ multiplied by $v$ from that at $z$ and multiplying by $y$ gives $D(v+s(v))\in\mathbb F_2$. It is nonzero since $s(v)\ne v$, hence is one. At $u=\sqrt v$, $c=\sqrt{yz}$, we obtain $e=0$. Thus $c$ is characteristic and
$$Q(c)=\operatorname{Tr}(D u s(u))=\operatorname{Tr}((\sqrt D u)^2+\sqrt D u)=0.$$
Applying this argument to all three pairs gives three distinct nonzero labels in $J$. They are the only ones. In fact $Q$ on the affine plane of characteristic solutions has mixed difference along $y,z$ equal to $\operatorname{Tr}(D(v+s(v)))=\operatorname{Tr}(1)=1$. Therefore its fourth value is one.

The bent masks already account for all $q(q-1)$ nonzero incidences of $J$ by equality of multiplicities with $D$. No non-bent mask can occur in $J$. Label zero is isolated, because the three-label formula never includes zero. The reciprocal labels in a triple sum to zero by the displayed formula. Any two different nonzero labels $c,c'$ determine $y=c+c'$ and $z=c^2/y$, giving the unique left-hand line. Its mask exists by the multiplication cover theorem. Thus every pair is realized once.

Every $J_c$ at nonzero $c$ meets $D_0$ in exactly the nonzero mask $(c^{-2},0)$ and zero. No $D_y$ has that intersection, and $J_0$ is different from each $D_y$ since it has no triple mask and is not $D_0$. Each $R_c$ avoids $D_0$ outside zero and has no triple masks, whereas every $D_y$ at $y\ne0$ has triple masks. Distinctness within each family follows from the pair intersections. Together these observations give $3q-1$ spaces.

### Exact packing calculation

The remaining finite assertion concerns $p=3,5$ only. A collection of bent spaces is a packing when different members meet only at zero. For each allowed exponent the verifier builds the binary polar matrices from the quadratic map itself, using every norm-one noncube. A mask is included just when its polar has full binary rank. For these dimensions the resulting set is unchanged across the norm-one parameters for fixed $p,k$. The program also checks every space from the three constructions against the enumeration.

Every $p$-space in $L^2$ has some intersection $U$ with the pure first axis and some projection $V$ onto the second axis, with $\dim U+\dim V=p$. The remaining datum is a linear map $V\to L/U$, recording the first-coordinate coset for each second coordinate. Conversely the full preimage of this graph is exactly one space with those data. The checker enumerates both binary subspaces by adjoining coset representatives one dimension at a time and removing duplicates by the sorted span, then assigns the coset images of the basis of $V$ successively. At each step it tests every new coset in the span, rejecting it if even one of its masks is nonzero and fails the polar test. Such a failure persists under every extension. This visits every admissible space exactly once.

Make those spaces vertices. Two are adjacent when their combined bases have binary rank $2p$. A packing is now a clique. The checker uses the Bron–Kerbosch algorithm to enumerate the inclusion-maximal cliques. Every finite clique extends to such a clique. Taking all subsets and removing duplicates therefore counts all packings including the empty one. In ascending order by size their counts are

* $1,44,260,224$ for $p=3$ at both exponents,
* $1,188,3194,5270,3565,310$ for $p=5$ and $k=1,9$,
* $1,157,1830$ for $p=5$ and $k=3,7$.

This gives the claimed maxima. Larger degrees in the checker test only the incidence formulas.
