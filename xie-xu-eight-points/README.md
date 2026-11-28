STATUS: PROVED

# The eight-element antipodal question for additive 2-matroids

The November 2026 Evidence Press paper asks whether the middle antipodal inequality holds on eight elements. It does. In an eight-element additive 2-matroid, let $`b_j`$ count the feasible $`j`$-element sets whose complements are also feasible. Then

$$
4b_4\ge5b_3.
$$

The full Boolean family attains equality, with $`b_4=70`$ and $`b_3=56`$. Combined with the smaller antipodal inequalities in the Evidence Press paper and Kahn and Neiman's conditioning theorem, the result proves weighted ultra log-concavity for rank at most five and for ground sets of size at most nine. Xie and Xu's Conjecture 4.4 in arbitrary rank remains open. [Evidence Press, version 0.2.0-candidate, 4 November 2026, first open project](https://evidencepress.org/releases/dependence-ultra-log-concavity/) · [Xie and Xu, arXiv:2408.09152v2, Conjecture 4.4](https://arxiv.org/html/2408.09152v2#S4) · [Kahn and Neiman, arXiv:0907.0243, Theorems 1 and 9](https://arxiv.org/pdf/0907.0243)

The verification status for the full theorem is **exact check, not lean checked yet**. Run `python check.py` in this directory with Python 3.10 or later and NumPy installed. Run `lake build` at the repository root. Lean proves two structural restrictions on the fourth elements of active triples, including the augmentation and disjointness conditions used by the verifier. The discharging argument and finite enumeration appear below. [Exact verifier](check.py) · [Lean file](Proof.lean)

## Definitions

Let $`V`$ be an eight-element set. The feasible sets form a hereditary family. Whenever two feasible sets $`s,T`$ satisfy $`|T|\ge |s|+2`$, some $`x\in T\setminus s`$ has $`s+x`$ feasible. Write $`s+x=s\cup\{x\}`$ and $`s-x=s\setminus\{x\}`$. A triple $`s`$ is active when $`s`$ and $`V\setminus s`$ are both feasible. Let $`H`$ be the active triples and $`r=|H|`$. Call a partition into two feasible four-sets successful, and let $`m`$ count these unordered partitions. The claimed inequality is $`5r\le8m`$, since $`r=b_3`$ and $`2m=b_4`$.

## Fourth elements

For $`s\in H`$, let $`E_s`$ consist of the points $`x\notin s`$ for which $`s+x`$ and its complement give a successful partition. Two necessary conditions on active triples will suffice.

1. For every $`s,t\in H`$, $`E_s\setminus t\ne\varnothing`$. Augment $`s`$ from the five-set $`V\setminus t`$. The complementary side of the resulting extension lies inside the feasible $`V\setminus s`$.
2. For disjoint $`s,t\in H`$, each point outside $`s\cup t`$ belongs to both $`E_s`$ and $`E_t`$. Indeed $`s+x\subseteq V\setminus t`$ and its complement is contained in $`V\setminus s`$. The symmetric argument applies to $`t`$.

In particular if $`E_s=\{x\}`$, no active triple contains $`x`$.

## No four-set contains four active triples

Distribute unit charge from each $`s\in H`$ equally among its $`d_s=|E_s|`$ incident partitions. Each fourth point specifies a different partition. Consider a successful partition $`A\mid B`$ with $`a\ge b`$ active triples on its sides. For $`s=A-i`$ active, $`i`$ and the $`b`$ missing elements of the opposite active triples belong to $`E_s`$. The same bound with the roles exchanged holds on $`B`$. For $`b=0`$, the charge is at most $`3/2`$. A degree-one triple must be alone on its side by the singleton consequence above, and all other degrees are at least two. When $`a,b>0`$, the bound $`a/(b+1)+b/(a+1)`$ is at most $`3/2`$ for $`(1,1),(2,1),(2,2),(3,2),(3,3)`$. For $`(3,1)`$, if any triple on $`A`$ has degree at least three, the charge is at most $`1+1/3+1/4<8/5`$.

It remains to assign a distinct low-charge partition to each $`(3,1)`$ partition whose three triples on $`A`$ all have degree two. Let $`I=\{i:A-i\in H\}`$ and let $`t=B-j`$ be the single opposite active triple. Each $`s=A-i`$ for $`i\in I`$ has $`E_s=\{i,j\}`$. Thus no active triple contains $`j`$ together with any $`i\in I`$, by condition 1. In the alternate partition $`s+j\mid t+i`$, only $`s`$ is active on its side, since each other triple contains $`j`$ and some member of $`I`$. On the other side every triple disjoint from $`s`$ must contain all three elements outside $`s\cup E_s`$, by condition 2. They constitute $`t`$, so only $`t`$ is active on that side. Choose one such alternate for each exceptional partition. Its unique degree-two triple is $`s`$, since $`t`$ has degree at least four. Its other completion recovers the exceptional partition, so the assignment is injective. Its image has type $`(1,1)`$. The charge of a pair is at most $`7/4+3/4\le2(8/5)`$. The unpaired partitions each have charge at most $`8/5`$. The total charge $`r`$ therefore satisfies the desired inequality.

## Four core triples

Now take a four-set $`X`$ with all four triples active and put $`Y=V\setminus X`$. Index the elements in each block by $`0,1,2,3`$. Since $`Y+i`$ is feasible for each $`i\in X`$, every quartet with one $`X`$-point and three $`Y`$-points is feasible. Let $`c`$ indicate success of $`X\mid Y`$. Let $`U_{ij}`$ indicate success of
$$
(X-i)+j\ \mid\ (Y-j)+i,\qquad i\in X,\ j\in Y.
$$
Let $`J=\{j\in Y:Y-j\in H\}`$. Each row of $`U`$ is nonempty. Indeed $`i`$ is the only possible completion in $`X`$ of $`X-i`$, and an active core triple contains $`i`$. Apply condition 1. Each $`j\in J`$ forces $`X+j`$ feasible, hence $`c=1`$ and column $`j`$ is full. The remaining 18 unordered partitions have two points of each block on each side. Let $`D`$ be the subset of these that succeed. Then $`m=c+|U|+|D|`$, where $`|U|`$ counts ones.

We first bound the number $`p`$ of active triples containing two $`X`$-points and the number $`q`$ containing two $`Y`$-points. Thus $`r=4+|J|+p+q`$. The bounds below involve only the data $`U,J,D`$, and allow independent choices of local quartet feasibility that may be globally inconsistent.

**Two $`X`$-points.** Fix opposite pairs $`P,P'=X\setminus P`$. Let $`A`$ and $`B`$ be sets of edges on the four labelled vertices of $`Y`$, recording exactly those pairs $`Q`$ for which $`P\cup Q`$, respectively $`P'\cup Q`$, is feasible. The successful partitions for this orientation are the edges $`d=\{Q:Q\in A,\ Y\setminus Q\in B\}`$; their graph in the opposite orientation has the complementary pairs as edges. For $`s=P+y`$, let $`Z_y`$ be the neighbors of $`y`$ in $`d`$. These are its possible fourth points in $`Y`$. For $`s`$ to be active:

* All three edges on $`Y-y`$ must be in $`B`$, by heredity of the five-set complementary to $`s`$.
* $`Z_y`$ must be nonempty. The two possible fourth points in $`X`$ both belong to $`P'`$, which is contained in an active core triple. Apply condition 1.
* If $`U_{iy}=0`$ for both $`i\in P'`$, no fourth point in $`X`$ succeeds. In that case $`J\subseteq Z_y`$, by condition 1 applied to each $`Y-j`$, $`j\in J`$.

Apply the same test with $`P,P'`$ exchanged. For each of the 64 possible $`d`$, take the largest number of passing triples over the $`2^{12}`$ choices of $`A,B`$ inducing $`d`$. Sum these bounds for the three opposite-pair groups in $`X`$.

**Two $`Y`$-points.** Fix opposite pairs $`Q,Q'=Y\setminus Q`$, take two graphs on $`X`$ defined by quartet feasibility as above, and let $`Z_i`$ denote the neighbors of $`i`$ in the corresponding successful graph. If $`s=i+Q`$ is active:

* All three edges on $`X-i`$ must occur in the graph for $`Q'`$, by heredity.
* Both $`U_{ij}`$ with $`j\in Q'`$ are one. Indeed $`(X-i)+j`$ lies in the five-set complementary to $`s`$, and its opposite side is a feasible quartet with one $`X`$-point.
* If $`J\cap Q\ne\varnothing`$, then $`Z_i\ne\varnothing`$. For $`j\in J\cap Q`$, both possible completions in $`Y`$ belong to the active triple $`Y-j`$, so use condition 1.

Test both orientations, maximize over the local graphs realizing a given successful graph, and sum over the three opposite-pair groups in $`Y`$. These six local maxima together bound $`p+q`$ since every mixed triple is counted in exactly one group.

## Exhaustive finite check

In each block encode pairs in lexicographic order $`01,02,03,12,13,23`$. The complement of index $`i`$ has index $`5-i`$. A balanced partition with an $`X`$-pair of index $`i<3`$ and a $`Y`$-pair of index $`j`$ has bit $`6i+j`$ in $`D`$. This encodes each unordered balanced partition once. For a fixed $`Y`$-pair of index $`j<3`$, the bits at $`6i+j`$ and $`6i+5-j`$ give bits $`i`$ and $`5-i`$ of its successful graph on $`X`$. This explains both array directions in the verifier.

For $`U`$, encode each nonempty row by an integer from 1 to 15 and sort the four rows. Among these sorted tuples retain the lexicographic minimum over the 24 relabellings of the columns, sorting rows again after each relabelling. This enumerates the orbits of the two independent block permutations. Full columns can still be permuted freely with $`U`$ fixed, so for each size of $`J`$ use the first $`|J|`$ full columns. Every $`D`$ is still examined for each representative. The counts of resulting cases at $`|J|=0,1,2,3,4`$ are $`230,87,22,5,1`$.

For each such pair $`U,J`$ and each of the $`2^{18}`$ choices of $`D`$, subtract $`8(c+|U|+|D|)`$ from five times the upper bound on $`r`$. Use the smallest possible $`c=[J\ne\varnothing]`$. For $`J=\varnothing`$ the largest upper excess is six. Thus $`c=1,J=\varnothing`$ cannot violate the inequality. For the other choices, 2,691 records have positive upper excess.

For each residual record reconstruct the successful partitions, and compute the fourth sets of all 56 triples by trying each fourth point. Force the four $`X`$-triples and the $`|J|`$ indicated $`Y`$-triples. Discard a record if any two forced triples violate conditions 1 or 2. Permit the other mixed triples compatible with every forced triple as vertices of a graph, joining two if they meet both conditions with each other. For disjoint triples it suffices to test the spare points on either one: the two successful partitions required are the same for the opposite triple. Any violating family requires a clique of size at least $`\lfloor8m/5\rfloor+1-4-|J|`$ among the optional triples. Exact branching finds none. The routine orders vertices by a proper greedy coloring, which bounds the size of a clique in each prefix, and considers a clique's last vertex followed by all its earlier neighbors. Thus pruning preserves every clique at the target size.

The primary verifier tests $`345\cdot2^{18}=90{,}439{,}680`$ records before its residual check. Its array operations use signed integers for the bounds and each excess has absolute value below 600. The optional residual file lists the four row masks, $`J`$, and $`D`$, as six decimal integers per line. The independent replay uses different orbit reductions, local conditions, and maximum-clique code. [Exact verifier](check.py)

## Weighted rank inequalities

For a nonempty additive 2-matroid on $`n`$ elements with element weights $`w_v\ge0`$, put $`a_j=\sum_{S\in\mathcal I,\ |S|=j}\prod_{v\in S}w_v`$. Its rank sequence is ultra log-concave if $`a_j/\binom nj`$ is log-concave with interval support. This holds whenever the rank is at most five or the ground set has at most nine elements. For any rank and $`n\ge8`$ it holds on each interval $`0,\ldots,5`$ and $`n-5,\ldots,n`$.

First suppose the weights are positive. Condition the probability measure proportional to the product weights by fixing a set $`P`$ of coordinates present and a disjoint set absent, on an event of positive probability. The family on the remaining coordinates is hereditary. Adjoining the common $`P`$ to two feasible sets preserves their cardinality difference and every augmenting element lies outside the fixed coordinates. Thus the conditioned system also has gap-two augmentation. On a $`2k`$-element conditioning the products of the masses of two feasible complementary sets are all equal, since each free element contributes its weight exactly once. The antipodal comparison in Kahn and Neiman's notation therefore reduces to $`k b_k\ge(k+1)b_{k-1}`$. For $`k=1,2,3`$ this is the two-, four- and six-point result of the predecessor, with an independent exact enumeration for the six-element case recorded in its supplement. For $`k=4`$ it is our theorem. If the rank is at most five and $`k\ge5`$, then $`b_{k-1}=0`$, as the complement of a $`(k-1)`$-set has $`k+1\ge6`$ elements. For $`n\le9`$ every even conditioning has size at most eight. Hence in either case all even conditionings have the antipodal pairs property. The positive-mass rank support is an initial interval by heredity. Apply Kahn and Neiman's Theorem 1. In arbitrary rank and $`n\ge8`$, their Theorem 9 with $`t=4`$ gives each asserted end interval using just the first four even conditioning sizes. Taking limits lets weights vanish while keeping the same ambient $`n`$; heredity again supplies interval support. [Kahn and Neiman, Theorems 1 and 9](https://arxiv.org/pdf/0907.0243) · [Predecessor's rank-four result](https://www.evidencepress.org/releases/dependence-ultra-log-concavity/)
