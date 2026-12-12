STATUS: PROVED

# How far can repeated changes of three coordinates take the ten-bit cube?

Suppose each move keeps seven independent binary components of the current ten-bit function. You can choose a different seven at every step. Require the function to remain almost perfect nonlinear (APN) and its components to be Hermitian forms in the same field model. Starting with the cube, can any number of such moves take you beyond the one-coordinate switches?

## Theorem

Identify the field of 1,024 elements with the five-dimensional vector space over the field of four elements. A vertex is a ten-dimensional binary space of Hermitian forms whose basis gives an APN function. Equivalently each derivative in a nonzero direction has fibers of size at most two. The distance between vertices is ten minus the dimension of their intersection. Join distinct vertices at distance at most three.

The component of the cube consists of 1,024 vertices. They are the cube and the 1,023 coordinate spaces of

$$x^3+v\operatorname{Tr}_{1024/2}(v^{-3}x^9),\qquad v\ne0.$$

Every pair in this component has distance at most two. The distance-one edges form 341 complete graphs on four vertices that share just the cube. The ninth power is isolated. More precisely, among admissible spaces retaining any given six independent coordinates there are exactly sixteen completions for the cube and just one for the ninth power. This last assertion concerns a single move from a Gold center.

The semilinear group gives 151,608,360,960 distinct images of each center in the fixed model. The cube images belong to pairwise disjoint components. These counts concern individual subspaces, before identifying equivalent functions.

## Scope and sources

[Budaghyan, Carlet and Leander](https://doi.org/10.1016/j.ffa.2008.10.001) constructed the switches. [Emanuele Bellini, arXiv 2611.10269, §§7–8](https://arxiv.org/html/2611.10269v1#S7) studied switching and [arXiv 2611.18358, Proposition 18 and §VII-B](https://arxiv.org/html/2611.18358v1#S7) treated completions from eight coordinates in the Hermitian model. The [seven-coordinate calculation](https://github.com/eb1386/mathproofs/tree/main/bellini-gold-radius) covers single moves of size at most three. This result considers six retained coordinates, which makes it possible to control paths of arbitrary finite length with moves of size at most three. The full classification in Bellini’s Conjecture 19 remains open here.

## Verification

The proof below gives the reductions. Run `python check.py` from this folder using Python 3.10 or newer and a C++20 compiler. The Python file contains all the source and needs no external data. The default is at most eight workers. The GOLD_THREADS environment variable sets the number of workers. Run `lake build` at the project root to check the Lean lemmas.

The exact checker visits 15,814 orbits representing 53,743,987 six-spaces at each center. It finds 859,903,792 seed and completion pairs at the cube and 53,743,987 at the ninth power. Every completion matches a known graph. Among the 1,024 vertices of the cube component, 2,046 pairs have distance one and 521,730 have distance two.

The proof uses exact computation. The calculation and the full theorem are not Lean checked yet. Lean proves the component implication from the local six-space exclusion, the dimension inequalities, the quotient tests and the numerical identities. The enumeration is separate.

## Proof

### Coordinates and admissibility

Let $K=\mathbb F_{1024}$. Use $g$ with $g^{10}+g^3+1=0$. The verifier checks that the powers of $g$ visit all 1,023 nonzero elements. A Boolean Hermitian form on $\mathbb F_4^5$ has the form $x^*Hx$, where conjugation on $\mathbb F_4$ is squaring. The ambient space has binary dimension $5+2\binom52=25$. Up to affine terms the invariant quadratic forms are exactly the Hermitian ones. We use [Bellini, §VII-A, Proposition 18 and the following rank distribution](https://arxiv.org/html/2611.18358v1#S7.SS1). The two inputs we need are as follows.

* In an admissible ten-space, every nonzero form has Hermitian rank at least four. Equivalently it cannot kill two distinct projective points.
* A ten-space is admissible if and only if every projective point is killed by exactly one nonzero form in the space. Here a form kills $p$ if its polar $B(p,y)$ vanishes for every $y$.

For the second test, ten component polars evaluated at $p$ form a binary linear map in $y$. Its kernel contains $0,p$. The derivative has at most two preimages per value precisely when the map has rank nine. The space of relations on these ten rows then has dimension one. Conversely, having at most one nonzero such relation forces equality because the rank is at most nine. Invariance under the three nonzero scalars of $\mathbb F_4$ reduces the test to $p=g^i$ for $0\le i<341$. The first input is the minimum-rank consequence of the Hermitian rank distribution. See also [Schmidt on Hermitian rank-metric codes](https://arxiv.org/abs/1702.02793).

Take the ten output bits of $x^e$ for the center $G_e$, where $e=3$ or $9$. Append the ten bits of $x^{12-e}$ and the five coordinates of $x^{33}$ in the basis $1,g^{33},\ldots,g^{132}$ of $\mathbb F_{32}$. All powers are divisible by three and all are quadratic. The polar rows on the projective representatives and the ten binary basis directions have rank 25 as a family of evaluation functionals, checked by elimination. Thus the forms are a basis. Write $(b,z)$ for coefficients in the first ten and last fifteen positions.

### Enumeration of the intersections

Fix any six-dimensional binary subspace $U$ of $G_e$. Its annihilator $A$ in the output is a binary four-space. The allowed input changes $x\mapsto a x^{2^j}$ act on the output by $y\mapsto a^e y^{2^j}$. These changes are semilinear over $\mathbb F_4$, preserve admissibility, and realize all cube multipliers for either exponent. The action on annihilators is by these transformations or their inverses, which give identical orbits.

Choose a nonzero vector of $A$ and multiply by a cube to place its exponent in $\{0,1,2\}$. For each of these anchors enumerate the three-dimensional subspaces in the complementary nine-space using reduced binary echelon bases. This makes $3\cdot788035$ marked cases. For each previously unmarked orbit, transform by the ten Frobenius powers and normalize in turn at all fifteen possible nonzero vectors. The resulting set contains every normalized member of this orbit. Retain each distinct set of fifteen vectors once. If its orbit has $t$ incidences with the three anchors, the orbit size is $341t/15$. Each normalized pair of a space and an anchor lifts to 341 marked originals, and each space has fifteen possible marks. The counts from the verifier are

$$1\cdot341+8\cdot682+92\cdot1705+15713\cdot3410=53743987={10\brack4}_2.$$

Thus 15,814 representatives suffice. No symmetry condition is imposed on the spaces completing them.

### All quotient points and all quotient four-spaces

Choose the reduced basis $a_0,\ldots,a_3$ of $A$. The map $b\mapsto q(b)=(b\cdot a_i)_i$ has kernel $U$. A completion through $U$ is uniquely determined by a four-dimensional subspace in the quotient with coordinates $(q,z)$. The verifier here includes the points with $z=0$ as well, so it tests every possible intersection dimension from six to ten.

For each $p$ and each $z$ the equations $B_{(b,z)}(p,y)=0$ on the ten basis vectors $y$ have rank nine on $b$ and are consistent. The program checks these properties while eliminating the ten rows. Their solutions are a linear lift $b_p(z)$ and $b_p(z)+k_p$, where $k_p$ is the nonzero Gold kernel vector. Give every quotient point the set of points $p$ killed by at least one representative.

A nonzero quotient point cannot be used if some representative kills two projective points. The program records these forbidden representatives by marking repeated occurrences of $b$ for each $z$ across the 341 solution pairs. The zero form is marked too, so the zero quotient point is omitted from the list of possible nonzero vectors. When $q(k_p)=0$, the two solutions have the same projected label and $U$ already supplies a nonzero form killing $p$. That projected label is forbidden. When $q(k_p)\ne0$ each label occurs at most once in this pair. These tests leave the surviving quotient points.

A quotient four-space is valid precisely when all fifteen nonzero vectors survive and their point sets are pairwise disjoint. Necessity follows from the two stated rank properties. For sufficiency, at every point already covered by $U$ there is no further killed form. At every remaining point the disjointness test permits at most one killed nonzero form. The rank bound on evaluation forces exactly one. This also explains why the program need not impose a separate lower bound on coverage.

Enumerate possible reduced echelon bases in order of increasing top bit. The next vector must vanish in all previous pivot positions and have a new higher pivot. Its translate by every member of the old span must survive. Two eligible points span a usable line if their sum survives and their point sets are disjoint. For each $p$ the labels of forms killing it are the projection of a linear space, so if any two points of the line kill $p$, all three do. This proves the early pair filter. For dimensions three and four all newly introduced point sets are also tested against each other and against the whole old span. The criterion never removes an admissible extension, and every subspace has just one such reduced basis.

### Identifying every completion

For a nonzero $v$ put $T_v(x)=\operatorname{Tr}_{K/\mathbb F_2}(v^{-3}x^9)$. The switched cube with parameter $v$ has component space

$$S_v=\{\ell(x^3)+\ell(v)T_v(x):\ell\in K^\vee\}.$$

These are the trace switches of [Budaghyan, Carlet and Leander](https://doi.org/10.1016/j.ffa.2008.10.001), in the parameter convention above. The ten ninth-power bits are independent, so $T_v\ne0$ and $S_v$ contains $U$ exactly when $v\in A$. If $v=\sum_i j_i a_i$, the quotient is the graph $z=(j\cdot q)T_v$. Testing this equation on the four basis vectors suffices. Both spaces have dimension four in the quotient and a graph of this kind has dimension exactly four. The ordinary center is the graph $z=0$.

The program requires the exact set of sixteen graphs at every cube seed, and just the ordinary center for every ninth-power seed. It rejects an unexpected graph, a duplicate, or any omission. Incidence totals count pairs of seeds and completions. No division by a constant multiplicity is used to infer the number of distinct completions. Each space at distance at most four has at least one six-space in the intersection and so is included. Taking the union of the known graphs gives exactly the claimed lists.

### Paths of arbitrary length

If $v\ne w$ and $v^3=w^3$ the trace terms coincide and $S_v,S_w$ meet in the hyperplane $\ell(v+w)=0$. Otherwise the two trace terms are distinct nonzero binary forms, hence independent, and the intersection is given by $\ell(v)=\ell(w)=0$. This gives distance one within each of the 341 triples and distance two between triples. Every switch has distance one to $G_3$. Thus the 1,024 spaces are already pairwise adjacent when moves of size at most two are allowed.

For a space $S$ of dimension ten and two other spaces $G,V$,

$$\dim(G\cap S)+\dim(S\cap V)\le10+\dim(G\cap V).$$

Indeed the sum of the two intersections lies in $S$, and their intersection lies in $G\cap V$. With $G=G_3$ and $S$ in the list, any move of size at most three gives a left side of at least $9+7=16$. Consequently $V$ retains six dimensions of $G$, placing it back in the list. Induction on path length proves closure for arbitrary finite sequences. The assertion does not extend this argument to four-coordinate moves starting at a switch. The ninth-power result follows at once from its six-space test.

### Counting images in the fixed Hermitian space

The stabilizer of either Gold center under invertible semilinear input transformations is exactly the 10,230 monomials $a x^{2^j}$ with $a\ne0$ and $0\le j<10$. Here is a direct argument. Write $e=2^d+1$, $d=1$ or $3$, and a binary-linear input transformation as $L(x)=\sum a_i x^{2^i}$ with indices modulo ten. Preserving the center implies $L(x)^e$ is an output-linear combination of the Frobenius powers of $x^e$, even if affine summands are allowed. For two digit positions nonadjacent in the step-$d$ cycle the coefficient of their two-digit exponent must vanish. This coefficient is the determinant of columns $(a_{i-d}^{2^d},a_i)$ at these positions. No other terms have this exponent as a function on $K$, since two distinct digits give an integer between 1 and 1022 with that unique binary expansion and repeated digits give a single digit.

The two rows are independent over $K$ because $L$ is surjective and $y^{2^d}$ cannot be a scalar multiple of $y$ on the field. Hence there is an independent pair of adjacent columns. Every column outside the pair and their immediate neighbors is parallel to both and vanishes. This confines the support of the $a_i$ to three successive positions. If two or more coefficients are nonzero, the first occupied position and the column following the last occupied position give independent columns at cyclic distance two or three, impossible. The monomials all work, proving the stabilizer claim.

The input group has size $2\prod_{i=0}^4(1024-4^i)$. Orbit-stabilizer gives 151,608,360,960 images of each center. Different cube images have disjoint components, since the center is the unique vertex in its component having 1,023 distance-one neighbors. A switch has three. These counts concern actual subspaces in a fixed model. They are not counts of extended affine classes, and there need not be only these components.
