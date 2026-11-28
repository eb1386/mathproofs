STATUS: PROVED

# Two small color classes on nonorientable surfaces

**Theorem.** For every fixed closed nonorientable surface $X=N_g$ and every $\varepsilon>0$, there is a representativity threshold beyond which every simple quadrangulation $G$ of $X$ has a proper coloring with colors $1,2,3,4$, with color four used exactly once and color three used on at most $\varepsilon |V(G)|$ vertices. Faces have four distinct corners. The same conclusion for the two last colors of a proper five-coloring holds for 5-chromatic simple even triangulations of $X$ at sufficiently large representativity. These are Questions 17 and 18 of Atsuhiro Nakamoto and Kenta Ozeki in the small-class sense of their Theorem 6. Their printed questions use equality. For every fixed positive density below $1/2$ for quadrangulations or $1/3$ for even triangulations, the argument below realizes both adjacent integer sizes, in particular exact equality whenever the requested size is integral. [Original questions](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p101.pdf#page=16)

**Quantitative bound.** Let $w$ be the edge-width, the shortest length of a noncontractible graph cycle. Put $d=g-1$, $c=2+2d^{3/2}$ and assume $w\ge\max(10000,48+24c)$. There is a distribution on proper four-colorings, each with a singleton fourth class, for which the probability that any specified vertex has color three or four is at most
$$
\frac{2225}{w}+\frac{c}{w-48}.
$$
The same order applies to the last two colors in the even triangulation result, using representativity of the triangulation. The estimate bounds the expected fraction of any nonnegative vertex weight in the two classes. The Klein bottle examples below prove that the inverse-width order is optimal for both questions.

## Reproduction

Run the standalone verifier with Python 3.10 or later. It uses only the standard library. The exact checks cover 1,732,164 adjacent-color assignments, 114 grids, 11,462 additional target sizes obtained by recoloring independent vertices, 2,422 odd triangulation bands and 270 two-coordinate punctures. The general surface arguments have written proofs. For the full theorem the verification status is **exact check, not lean checked yet**. The Lean lemmas certify the finite palette, the radius and cost inequalities, the finite subset count for prescribed cardinalities, the two-coordinate estimate and the finite sum used in the averaging bound. Their axiom reports are included in `Proof.lean`.

```sh
python check.py
```

In a Lean 4 project with Mathlib, check the file directly with `lake env lean -DwarningAsError=true Proof.lean` from this directory. If the file is installed at the project root as the `Proof` build target, run `lake build Proof`.

## Choosing a shortest essential cycle

Suppress the inside of any contractible nonfacial four-cycle and replace it with a single square, repeating until the quadrangulation $G_0$ is 4-reduced. Each operation leaves a subgraph. Conversely, portions of an old walk in the suppressed disk may be replaced by no-longer paths in its four-cycle boundary with the same endpoints and the same relative-endpoint homotopy in the closed surface. The disk is bipartite by its even face boundaries, so an excursion between opposite corners already uses at least two edges. Closed walks wholly within a suppressed disk are contractible. Rerouting a shortest essential cycle through every suppression and extracting a noncontractible simple circuit gives $\mathrm{ew}(G_0)=\mathrm{ew}(G)=w$. [Width conventions and four-cycle reduction](https://web.math.princeton.edu/~pds/papers/collocalbip/paper.pdf#page=4)

Choose a shortest essential cycle $C$ of $G_0$. In the original graph $G$ it is isometric. Indeed a path shorter than the shorter of the two $C$-arcs between its endpoints splits $C$ into two closed walks both shorter than $w$, one of which has to be noncontractible. Thus ordinary distances between vertices on $C$ equal cycle distances. The same disk reroutings preserve all pairwise distances among core vertices. We will choose the puncture $v$ from the core.

Every simple cycle of $G-v$ that bounds a disk containing a chosen core vertex $v$ has length at least six. Its length is even since every face of $G$ has even length. A shorter one would have length four in the simple graph. Apply the same four-cycle reroutings, now in the punctured surface $Y=X-\{v\}$. The puncture lies outside the interior of every suppressed disk. If $v$ lies on the four-cycle boundary, choose the boundary route avoiding $v$, which may still have length at most two for opposite corners. A disk minus a point on its boundary is simply connected, so the required homotopy avoids $v$. A puncture-essential closed walk of length at most four would survive in $G_0-v$. Splitting at repeated vertices and cancelling backtracks gives a puncture-essential simple circuit of length at most four. As $w>4$ it is contractible in $X$, so it would be a nonfacial four-cycle enclosing $v$ in the 4-reduced core. This is impossible.

## A long connected set in each distance layer

Fix a vertex $a$ of $C$ and write $f(z)=d_G(z,C)$. For each integer $i\in[w/100,w/50]$ put $r=i+1/2$. There is a connected subgraph $P_i$ of $G_0$ whose vertices satisfy $|f-r|\le2$, whose diameter in the original graph is at least $w/4$, and on which the integer $d_G(a,z)$ assumes every value in $[w/5,w/4]$.

Triangulate each square of the embedded core by one auxiliary diagonal and extend $f$ affinely over the resulting triangles. Corners of any square have old graph distance at most two, so their values of $f$ differ by at most two. Let $K$ be the subcomplex consisting of all triangles meeting $f\le r$ and their sides. On its vertices choose a nearest vertex of $C$ as a projection, fixing vertices of $C$ itself. These vertices of $K$ have $f\le r+2$. The projections of the ends of a triangle edge have distance at most $2r+6$ in $G$, hence also along $C$ by isometry. Map the edge along the shorter $C$-arc. The three projected edge lengths sum to at most $6r+18<w$, so their union in the metric circle $C$ is contained in an arc of length at most $3r+9$. Indeed its closed boundary walk misses a point, and in the resulting real interval it travels every segment of its image twice. Extend the projection across the triangle inside that arc. This defines a continuous map $\pi:K\to C$ fixing $C$.

Every closed walk in $K$ represents, up to a change of base point, its projected walk in the original surface. Choose a shortest path to the foot of each vertex. An edge together with its two foot paths and the reversed projected arc gives a closed curve of graph length at most $4r+12<w$ after homotoping an auxiliary diagonal to a two-edge facial route. It is contractible. Multiplying these relations for an edge walk gives the assertion, and any loop in the subcomplex can be homotoped to such a walk.

Cut the surface along $C$. Let $\Gamma$ be a chosen resulting boundary circle, and $U$ the component of the lifted sublevel set $f\le r$ touching $\Gamma$. The half-integer level contains no vertex and is regular in this piecewise linear triangulation. Thus $U$ is a compact surface with boundary. It contains no other boundary circle from the cut. This is immediate for one-sided $C$. For two-sided $C$, a path from one bank to the other could be closed along the seam after gluing to give a loop with mod-two intersection one with $C$. More explicitly push its connecting seam arc to one bank, so just the other end crosses the seam. But it lies in $K$ and represents a power of $C$, which has zero mod-two self-intersection when two-sided. This is impossible.

The surface $U$ is orientable. Any closed curve in it can be pushed into its interior off the seam. Its original class is a power of $C$. When $C$ is two-sided this power preserves orientation. When $C$ is one-sided its mod-two intersection with $C$ equals the exponent modulo two, and disjointness forces the exponent even. Thus all loops in $U$ preserve the local orientation. On $\Gamma$ the projection has degree of absolute value one or two according as $C$ is two-sided or one-sided. The oriented boundary of $U$ is nullhomologous in $U$, so its component degrees under the projection sum to zero. At least one other boundary component at level $r$ therefore has nonzero degree and maps onto $C$.

Take the union of the boundaries of the original squares traversed by this last level curve, projected back to $G_0$, and call it $P_i$. The squares occur in a connected chain, and each corner has $f$ within two of $r$. If a point on the level curve projects to $a$, a vertex of its triangle is within $r+2$ of its foot, which in turn is within $3r+9$ of $a$ along $C$. So some vertex of $P_i$ has $d_G(a,z)\le4r+11$. Taking the point mapping to a vertex of $C$ at cycle distance $\lfloor w/2\rfloor$ from $a$ similarly gives another vertex with distance at least $\lfloor w/2\rfloor-4r-11$. These extremes differ by at least $w/4$ and contain the whole interval $[w/5,w/4]$ for the specified $r,w$. Along graph edges the distance to $a$ changes by at most one. This proves the claim.

## Sampling a puncture and controlling its enclosing cycles

Independently choose $i$ uniformly from the integers in $[w/100,w/50]$ and $j$ uniformly from those in $[w/5,w/4]$. Choose any one $v\in P_i$ with $d_G(a,v)=j$. For each fixed original vertex $u$ and integer $k\ge0$,
$$
\Pr(d_G(u,v)\le k)\le \frac{48000(k+1)^2}{w^2}.
$$
Indeed the event confines $j$ to $2k+1$ choices and confines $i$ to at most $2k+5$ choices because $|f(v)-i-1/2|\le2$. The original parameter intervals have at least $w/200$ and $w/40$ integer choices respectively. Finally $(2k+1)(2k+5)\le6(k+1)^2$.

Fix the outcome $i,j,v$ and let a simple cycle $W$ of $G-v$ enclose $v$ in its original disk. Write $\ell$ for its length. When $\ell<w/10$, every $x\in W$ satisfies
$$
d_G(v,x)\le 5\ell/4+4.
$$
To see this, an arbitrary vertex of $C$ in the interior of that disk has distance at most $\ell/4$ to $W$. The $C$-segment containing that vertex inside the open disk has length at most $\ell/2$, since replacing it by the shorter bounding arc of $W$ cannot shorten the essential cycle. Its nearer endpoint gives the stated distance.

The closed disk cannot contain all of $P_i$. Otherwise any vertex of $P_i$ would reach $W$ within $r+2+\ell/4$ edges. Follow its shortest path to $C$ until it hits $W$, or end at a vertex of $C$ in the disk and use the preceding $\ell/4$ estimate. Any two vertices of $P_i$ would then have distance at most $2r+4+\ell<w/4$ by joining the two hits along $W$. This contradicts its diameter. Since $P_i$ is connected, it meets $W$ at a vertex $y$ with $f(y)\ge r-2$ on its way from $v$ to the exterior of the disk.

Follow a shortest path from $v$ to $C$. If it hits $W$ at $x'$, then $f(x')\ge f(y)-\ell/2$ by the shorter boundary arc, and $d_G(v,x')=f(v)-f(x')\le\ell/2+4$. If it stays inside the disk, its foot on $C$ has distance at most $\ell/4$ to $W$. Moreover $C$ itself meets $W$, forcing $f(y)\le\ell/2$ by another boundary arc. Thus $r-2\le\ell/2$ and $d_G(v,W)\le r+2+\ell/4\le3\ell/4+4$. Every point of $W$ is within $\ell/2$ along it from a hit, giving the required bound for its vertices.

## Edge costs for the punctured and closed surfaces

Put
$$
A(u)=\min\left(1/3,\max\left(20/w,\frac{5}{1+d_G(u,v)}\right)\right),
\qquad a_{ux}=\min(A(u),A(x)).
$$
Every puncture-essential simple circuit costs at least two. For circuits of length at least $w/10$ this holds by the baseline $20/w$. A shorter one is contractible in the closed surface and encloses $v$, with length $\ell\ge6$ by the core reduction. Its cost is at least $\ell\min(1/3,5/(5+5\ell/4))\ge2$ by the distance bound.

Use correction cost $b_e=0$ when both endpoints are in the closed radius-24 ball about $v$ and $\eta=c/(w-48)$ otherwise. Every essential circuit in the closed surface has cost at least $c$. If it misses this ball all its edges have positive cost and its length is at least $w$. Otherwise fix a shortest path from $v$ to each ball vertex. Each excursion between successive visits to the ball can be closed to $v$ using at most 48 extra edges. Each zero-cost edge gives a based loop of length at most $49<w$. These based loops multiply up to conjugation and backtracking to the original circuit, so one excursion closes to a noncontractible loop and has at least $w-48$ positive-cost edges. On each positive-cost edge the larger endpoint distance is at least 25, hence $a_e\le\max(20/w,5/26)$ and $a_e+\eta\le1/3$ by the threshold for $w$.

## Matching the period on the puncture

Orient the graph edges. For edge costs $u_e$ use the norm on real homology obtained by minimizing $\sum_e u_e |z_e|$ over homologous real edge cycles. This is the quotient of weighted sum of absolute values on graph cycles by the subspace of face boundaries. For $Y$, use the graph $G-v$ and the faces not incident with $v$. They are a deformation retract model for $Y$: the punctured incident quadrangles retract onto their edge paths opposite $v$, compatibly along each open edge toward $v$. This description is valid when the boundary of the deleted star visits a vertex more than once.

We need two norm estimates.

**Integral classes.** If every simple circuit of nonzero real homology costs at least $w_0$, every nonzero vector of the integral homology lattice modulo torsion has real norm at least $w_0/2$. Take an integral representative and any homologous real representative obtained by adding a real combination of face boundaries. For one common uniform $U\in(0,1/2)$ round each face coefficient $s$ by
$$
A(s)=\tfrac12\big(\lfloor s+U\rfloor+\lfloor s+1-U\rfloor\big).
$$
This is nondecreasing, half-integral, and commutes with integer translations. It is odd away from finitely many exceptional values of $U$ for our finite set of inputs, by the identity between the floors with opposite signs. Its expectation is $s$, since the two uniform shifts together average the floor over one unit interval. Orient the edges and faces arbitrarily. A real edge coefficient $m+\sigma s+\sigma't$, with $m$ integral and face incidence signs $\sigma,\sigma'\in\{-1,1\}$, is rounded to $A(m+\sigma s)-A(-\sigma't)$. This includes a repeated incident face or a missing side with coefficient zero. Monotonicity fixes the weak sign of the difference, so its expected absolute value is exactly $|m+\sigma s+\sigma't|$. Multiply by each edge cost and sum. Some rounding has mass at most the original. Doubling the rounded cycle gives an integral circulation representing twice the original real class. Orient edge copies by their signs and decompose the circulation into directed simple circuits with the same total cost. One has nonzero real class and therefore costs at least $w_0$. Infimizing proves the estimate for nonnegative costs, also on our punctured complex.

**Dual lattice.** Suppose the rank is $d>0$ and each nonzero integral lattice element has norm at least $w_0/2$. The covering radius of twice the integral dual lattice in the dual norm is at most $2d^{3/2}/w_0$. Indeed, for the primal norm ball $K$ take a John ellipsoid $E\subseteq K\subseteq\sqrt d E$, and use $E$ as Euclidean unit ball. The Euclidean length of every nonzero lattice element is at least $w_0/2$. Banaszczyk's Euclidean transference inequality bounds the covering radius of the integral dual lattice times that shortest length by $d/2$. The dual norm is at most $\sqrt d$ times the dual Euclidean norm, and doubling the dual lattice doubles its covering radius. This proves the claim. The closed-surface $b$ seminorm on homology here is a norm. Its nullspace is spanned by classes supported entirely on zero-cost edges, by finite-dimensional minimization of a polyhedral seminorm on an affine space. All such cycles are nullhomologous, since a simple circuit of zero cost could not be essential. [Banaszczyk, Theorem 2.2](https://doi.org/10.1007/BF01445125)

Use the standard crosscap generators of $H_1(Y;\mathbb Z)=\mathbb Z^g$. Up to orientation the boundary of the puncture is $2t$, where $t$ is the sum of those generators. Thus $t$ is primitive, and capping the puncture gives the closed free homology lattice $H_1(X;\mathbb Z)/{\rm tors}=\mathbb Z^g/\mathbb Zt$. Let $p$ be graph edge parity on $Y$, a cohomology class over the two-element field since each filled facial boundary has even length. Write $j\in\{0,1\}$ for $p(t)$.

The integral-class estimate with the $a$-costs gives $\|t\|_a\ge1$. The real functional $t\mapsto j$ on its span therefore has norm at most one. Hahn–Banach extends it to a functional on real homology, then, after pullback to cycles, to an edge cochain $z$ with $|z_e|\le a_e$. Its periods define that functional, also denoted $z$. Take an integral functional $\lambda$ on punctured homology with $\lambda(t)=j$ and reductions modulo two equal to $p$. Extend $t$ to an integral basis, and choose on every other basis element the representative zero or one of its parity.

The real period difference $z-\lambda$ annihilates $t$ and hence descends to closed real homology. By the dual-lattice estimate with the $b$-costs, some even integral closed-surface functional $\mu$ has
$$
\|z-\lambda-\mu\|_{b,*}\le 2d^{3/2}/c\le1 .
$$
For $d=0$ the difference is zero and take $\mu=0$. Pull this error functional back to closed-graph cycles and use Hahn–Banach to obtain a cochain $e$ with $|e_f|\le b_f$ on every edge $f$. For a seminorm on the edge space, first quotient by its zero-cost subspace, on which the prescribed error on cycles vanishes. The adjustment vanishes on zero-cost edges. Restrict it to $G-v$. The cochain $z-e$ has integral periods whose reductions modulo two equal $p$. Define
$$
s_u=\min(1/3,A(u)+\eta).
$$
Then $|(z-e)_{ux}|\le\min(s_u,s_x)$. For a zero-cost edge the $a$ bound alone suffices. For every other edge one endpoint is at distance at least 25, so $a_{ux}\le\max(20/w,5/26)$ and $a_{ux}+\eta\le1/3$. Thus clipping the vertex radii to $1/3$ preserves the inequality.

## Rounding the height to three colors

Integrate $z-e$ along paths on the universal covering tree of the connected graph $G-v$ to get a real height $h$. Connectivity follows because two neighbors of $v$ consecutive in its surface rotation are joined by the two-edge path around their intervening quadrangle, avoiding $v$. Bipartition the tree by distance parity from a root. For a covering transformation the height changes by an integer $k$, and the two bipartition parts are swapped precisely when $k$ is odd. This follows from the chosen period reductions.

Add a common real phase $\theta$ uniform in $[0,2]$ to all heights. At a point of radius $s$ assign an ordered pair of colors, one for each bipartition part, as follows. Around each even integer $k$, change the pair through the sequence
$$
(1,2),\quad(3,2),\quad(3,1),\quad(2,1)
$$
at heights $k-s,k,k+s$, respectively. Around each odd integer use the same sequence with the entries of every pair exchanged. In the intervals between successive windows the end and start states agree. The finitely many threshold equalities modulo two for this finite base graph have zero probability. The rule descends to the base, because increasing height by one interchanges the entries of its pair.

An edge cannot skip two consecutive transitions in either direction, even when its endpoints have different radii $s,t$. Number the transitions of every schedule by integers, in common order. The difference between transition number $j+1$ of radius $t$ and transition number $j$ of radius $s$ is, in cyclic order, $s$, $t$, or $1-s-t$. Each is at least $\min(s,t)$ because both radii are at most $1/3$. If the state indices at the two endpoints differed by at least two, their heights would have a difference strictly exceeding this bound, contrary to the cochain inequality. Equal or consecutive states always give different colors on opposite bipartition parts, by inspection of the displayed pairs and their exchanges. The coloring is proper.

For fixed $v$ and $u\ne v$, the entry for a lift of $u$ takes color three on one interval of length $2s_u$ per period two, giving conditional probability $s_u$. Give $v$ color four.

For fixed $u$ let $D=d_G(u,v)$. Telescoping gives
$$
\mathbb E\frac1{1+D}
=\sum_{k\ge0}\frac{\Pr(D\le k)}{(k+1)(k+2)}.
$$
For $m=\lfloor w/200\rfloor$, terms with $k<m$ sum to at most $48000m/w^2\le240/w$. The remaining probabilities are at most one, giving a tail $1/(m+1)\le200/w$. The chance that $u=v$ is at most $48000/w^2\le5/w$. On every other outcome the conditional probability of color three is $s_u\le20/w+5/(1+D)+\eta$. Adding gives the stated $2225/w+\eta$. All estimates concern the original vertex set, including vertices removed during the preliminary four-cycle suppressions.

## Even triangulations

For fixed $X$, Nakamoto's structure theorem gives $T$ as the face subdivision of an even-faced graph $H$ for sufficiently representative 5-chromatic even triangulations. There is one new center in each face of $H$, joined by spokes to all boundary vertices, and the centers form an independent set. If $H$ admitted a three-coloring, the centers could share a fourth color in $T$, so $H$ needs at least four colors. At each center keep alternate spokes in its even cyclic order. Each deleted spoke merges its two incident triangles to a quadrangle. Simplicity ensures the neighbors in the link of a center are distinct. There are at least four, since degree two in a simple triangulation would give the union of two triangles as a whole spherical component. Thus all four corners of each merged face are distinct. The resulting spanning quadrangulation $G$ contains $H$. [Nakamoto's structure theorem](https://doi.org/10.1016/j.disc.2007.05.028) · [Nakamoto, Noguchi and Ozeki, Theorem 16 and alternating-spoke construction](https://tgt.ynu.ac.jp/ozeki/2016NNO2.pdf#page=9)

Write $m=\mathrm{fw}(G)$ for the minimum number of graph intersections with an essential simple closed curve. In a cellular embedding a minimum curve may be taken to meet the graph only at vertices. Equivalently it is represented by a radial walk alternating between graph vertices and face centers, using at most $2m$ steps. Passing a crossing of an edge to an endpoint gives a vertex intersection, followed by the two arcs in its incident faces. Any resulting repeated radial vertex can be split, retaining an essential closed walk of no greater length. A shortest essential radial circuit thus visits each used face at most once. Its arc inside a quadrangle can cross the single restored spoke there at most once, by drawing the arc as a chord in a disk. This gives $\mathrm{fw}(T)\le2m$. Consequently the preceding bound applies at quadrangulation edge-width $w\ge\mathrm{fw}(T)/2$. Use palette $2,3,4,5$, restrict to $H$, and color all centers one. All four colors occur on $H$. The singleton persists, the vertexwise estimate for the last two colors holds on every old vertex, and centers receive color one. [Representativity convention](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p101.pdf#page=2)

## Prescribing the integer size

Let the palette size be $k$, equal to four or five according to the case. Write $n$ and $e$ for the numbers of vertices and edges, and $q$ for the uniform marginal bound on the last two colors. With weight $1+\deg(u)$ at each vertex, some coloring has its set $P$ of vertices in those two colors satisfying
$$
 |N[P]|\le \sum_{u\in P}(1+\deg(u))\le q(n+2e).
$$
The first inequality counts the closed neighborhood by a union bound. With $\chi=2-g$, Euler's formula gives $n+2e=5n-4\chi$ for quadrangulations and $7n-6\chi$ for triangulations. Thus $M=q(n+2e)=o(n)$ uniformly for fixed $g$ as representativity tends to infinity. The initial penultimate class has size $p\le M$. The vertices outside $N[P]$ use only the other $k-2$ colors. One such independent class contains a set $A$ of at least $(n-M)/(k-2)$ vertices outside $N[P]$. No member of $A$ has a neighbor of the penultimate color. For every integer $r$ from $p$ through $p+|A|$, recolor exactly $r-p$ members of $A$ to the penultimate color. This keeps the coloring proper and leaves its singleton fixed.

In particular, for every fixed $0<\varepsilon<1/(k-2)$, all sufficiently representative graphs in the relevant family realize penultimate size $\lfloor\varepsilon n\rfloor$ and $\lceil\varepsilon n\rceil$. Indeed $n$ tends to infinity with representativity, so these integers lie between $p$ and $p+|A|$. When $\varepsilon n$ is integral this gives the exact equality appearing in the printed questions. When it is nonintegral, no color class has that literal cardinality.

## Exact third-class sizes on the Klein bottle

For odd $S\ge R\ge3$, take the square grid with the identifications
$$
(i,j+R)\sim(i,j),\qquad (i+S,j)\sim(i,-j).
$$
This is a simple 4-regular quadrangulation of the Klein bottle on $n=RS$ vertices. It has representativity and edge-width $R$. Among proper four-colorings with a singleton, the least possible size of a second class is exactly $S-1=n/R-1$. Thus the inverse-width order in Question 17 is necessary even at degree four. Twisted cycle bundles and their chromatic numbers are classical, and Nakamoto and Ozeki already used disjoint odd columns for a lower bound on three-colorings of orientable quadrangulations. [Klavžar and Mohar](https://users.fmf.uni-lj.si/mohar/Reprints/1995/BM95_JGT19_Klavzar_GraphBundles.pdf) · [Nakamoto and Ozeki, §3](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p101.pdf#page=15)

For the width, use the radial representation of an essential noose by a sequence of graph vertices in common faces. Lift to the square tiling. Each transition changes either coordinate by at most one. A nonidentity deck transformation changes the horizontal coordinate by a nonzero multiple of $S$ or is a nonzero vertical translation by a multiple of $R$. Thus at least $R$ transitions are needed. A straight vertical circle through the interiors of horizontal grid edges attains $R$ crossings. The vertical graph cycles attain edge-width $R$ by the same displacement bound.

In any proper coloring with a singleton, that vertex together with any other color class meets every odd cycle, since deleting them leaves two independent classes. There are $S$ disjoint vertical $R$-cycles. This proves the lower bound.

For equality, in each column $0\le i<S$ mark the vertex at height $m_i=i\bmod2$. Different marks are joined by exactly one edge, across the reflected seam between the two height-zero marks in the first and final columns. Give one of the endpoints color four and all other marks color three. Each remaining vertex has a unique height representative $m_i< j<m_i+R$. Use the parity of $i+j$ as its two-coloring. Vertical edges on the remaining path join consecutive heights. In consecutive columns before the seam every surviving horizontal edge has equal height representatives, because the two cut positions differ by one. Across the seam the height representatives are $j,R-j$, both in $1,\ldots,R-1$. Their parity contributions, together with horizontal coordinates $S-1,0$, differ because $R$ and $S$ are odd. This proves properness.

For completeness these graphs need four colors even without the singleton condition. A three-coloring assigns each directed edge an increment $+1$ or $-1$ on the three-cycle. Around every face the sum is even, divisible by three and at most four in absolute value, hence zero. The integral sum down a full vertical oriented column is then unchanged on sliding to each next column through squares. Reflection at the seam reverses it, so it must be zero. This is impossible on a column of odd length. The displayed coloring attains chromatic number four.

Now add a center to each square and join it to all four corners. The resulting simple even triangulation $T$ has $2RS$ vertices and degrees four and eight. Adding edges and vertices preserves the lower bound $R$ on representativity, and the vertical essential $R$-cycle remains, so both representativity and edge-width equal $R$.

Suppose $T$ had a proper four-coloring. Each old square would have at most three corner colors because of its center. Its boundary would therefore give a backtracking closed walk in the simple graph $K_4$. The vertex and edge coloring map on the old grid would extend across all square disks to a continuous map from the Klein bottle into $K_4$. The vertical fiber is a torsion class in integral homology, since sweeping once horizontally identifies it with its reverse. It must map to zero in the torsion-free first integral homology of a graph. The edge parity functional on $K_4$ takes the image of that odd vertical cycle to one modulo two, a contradiction. Giving all centers a fifth color proves $\chi(T)=5$.

For each pair of successive odd columns consider the band consisting of those two cycles, the edges between them and the centers in its strip with their spokes. It cannot be three-colored. Consecutive square centers see the two ends of their shared edge, which have distinct colors, so all centers in the band would have one common color. No column vertex could use that color, contradicting oddness. The reflected seam band has the same structure. In any proper five-coloring the union of any two classes meets each of the $S$ bands. An old vertex belongs to two bands and a center to one. If one class is a singleton, each other class has size at least $\lceil S/2\rceil-1$. This also makes the inverse-width order necessary in Question 18.
