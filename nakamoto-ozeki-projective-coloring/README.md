STATUS: PROVED

# Two small color classes in a projective quadrangulation

Every simple nonbipartite quadrangulation of the projective plane on n vertices has a proper four-coloring with one color used once and another used at most K√n times, for an absolute constant K. Here every face is bounded by a four-cycle. On an infinite family, every other color in any four-coloring with a singleton is used at least √n−1 times.

This answers the projective-plane question attributed to Atsuhiro Nakamoto and Kenta Ozeki in §5 of Louis Esperet and Matěj Stehlík, arXiv:1509.07716. Their earlier upper bound depends on the maximum degree. Nakamoto and Ozeki's Question 17 on general nonorientable surfaces is broader. [Esperet and Stehlík, §5](https://arxiv.org/pdf/1509.07716#page=13) · [Nakamoto and Ozeki, Question 17](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p101.pdf#page=16)

The full theorem has a reviewed written proof, **exact check, not lean checked yet**. The checker constructs proper colorings on all square-grid examples of side 2 through 16. On the 256-vertex grid the second class has 15 vertices. On a 209-vertex example of maximum degree 204 it has two. The program also tests all 8, 256 and 32,768 diagonal choices in the three smallest grids. Run `python check.py` in this folder and `lake build` at the repository root. Lean checks the finite counting argument and the construction of four color classes from a transversal inducing one edge. [Exact verifier](check.py) · [Lean proof](Proof.lean)

## One selected diagonal in every face

Let $`D`$ have the same vertices as $`Q`$ and both pairs of opposite vertices of every face as edges. Record each face's own two diagonals even when the same unordered pair occurs in several faces. Distances always mean shortest path distances in $`D`$.

**Selection lemma.** For every choice of one diagonal in each face, some connected component of the chosen edges contains two vertices adjacent in $`Q`$.

This follows from the established rainbow-face theorem: coloring by component labels would otherwise give a proper coloring with a repeated label in every face. Mohar's Theorem 1 even guarantees at least three faces with four distinct colors in every proper coloring. The following argument proves the one-face version needed here. [Mohar, Theorem 1](https://users.fmf.uni-lj.si/mohar/Reprints/2002/BM02_DM244_Mohar_ProjectivePlane.pdf#page=2)

Suppose all components were independent in $`Q`$. Map every vertex to its component in the spanning graph of chosen edges, including singleton components. Form a *simple* graph $`H`$ on these labels, joining two labels whenever an original edge joins them. Map every original edge to its corresponding edge in $`H`$. The boundary of a face with a selected diagonal maps, up to cyclic rotation, to the closed walk $`x,y,x,z,x`$. It contracts by two backtracks. The edge map therefore extends continuously over all the facial disks to a map from the projective plane to $`|H|`$. The induced map on fundamental groups is trivial because the domain group has order two and the target is a free group. The map lifts to the universal covering tree of $`H`$. Every original edge lifts to a single tree edge. Pulling back the bipartition of the tree gives a bipartition of $`Q`$, contrary to the hypothesis. This proves the lemma.

**Planarity lemma.** The graph $`D`$ is planar. Lift $`Q`$ to the sphere. Every cycle of the connected lift has even length, since the sphere has trivial first mod-two homology and the facial walks are even. The antipodal map interchanges the two parts of its bipartition: if it preserved them, they would descend to $`Q`$. Draw the diagonal joining the black vertices inside every lifted quadrangle. Each base vertex has exactly one black lift. Over each base face the two lifted faces contribute its two different diagonals. Their interiors are disjoint in the sphere, giving a planar drawing of $`D`$. Around a white vertex the black neighbors are connected by consecutive black diagonals. Replacing each length-two segment through white vertices by such a path shows $`D`$ is connected. Parallel copies have the same length and do not change the vertex metric. This spherical diagonal construction is also part of the correspondence between projective quadrangulations and strongly involutive self-dual maps. [Damásdi, Part I](https://arxiv.org/abs/2610.06300)

## A short diagonal path joining adjacent vertices

Put $`r=\min_{uv\in E(Q)} d_D(u,v)`$. The next lemma supplies the bound needed for the coloring.

**Distance lemma.** Let $`C`$ be the universal constant in Jørgensen and Lang's Theorem 2 for planar graphs, and put $`s=3\lceil\sqrt n\rceil`$. Then

$$
r\le 2s+C(s+1).
$$

At scale $`s+1`$, their theorem gives a cover of the planar graph metric by sets of diameter at most $`C(s+1)`$ such that every closed ball of radius $`s+1`$ meets at most three sets. Intersect the sets with the finite vertex set, retain a finite subcover and fix a total ordering of its members. Restricting the cover preserves both properties. [Jørgensen and Lang, definition on p. 2 and Theorem 2 on p. 4](https://arxiv.org/pdf/2004.10576)

Independently for each cover set $`U`$ choose an integer $`h_U`$ uniformly from $`\{0,\ldots,s\}`$. Give each vertex $`v`$ the label of the earliest set for which $`d_D(v,U)\le h_U`$. Every vertex has a label since the original sets cover. A label class lies inside the $`s`$-neighborhood of a single set and has weak diameter at most $`L=2s+C(s+1)`$, measured in $`D`$.

Call a diagonal $`xy`$ cut when its endpoints get different labels. Only sets within distance $`s`$ of $`x`$ or $`y`$ enter the choice. Every such set meets the closed $`(s+1)`$-ball about $`x`$, since $`d_D(x,y)=1`$. There are at most three. For each one, the two integer distances to $`U`$ differ by at most one. At most one radius value can include exactly one endpoint. If no inclusion differs, the earliest eligible labels agree. Thus the cut probability is at most $`3/(s+1)`$.

Suppose $`r>L`$. The two cuts in any face depend on disjoint families of radii. Indeed, any set relevant to both diagonals would contain points within distance $`s`$ of one endpoint of each, giving those endpoints distance at most $`L`$. They are adjacent in $`Q`$ because they belong to different diagonals of the same quadrangle. The cut events in this face are therefore independent. By Euler's formula $`Q`$ has $`n-1`$ faces, so the expected number with both diagonals cut is at most

$$
\frac{9(n-1)}{(s+1)^2}<1.
$$

Some assignment has no face with two cuts. Choose an uncut diagonal in each face. Every component of the chosen edges has one label, so its weak diameter is at most $`L`$. The selection lemma places two original neighbors in the same component, contradicting $`r>L`$. This proves the distance lemma.

## From the path to four colors

Choose an original edge $`uv`$ realizing $`r`$ and a shortest $`u`$–$`v`$ path in $`D`$. Its vertex set $`S`$ has $`r+1`$ elements. Every other pair of its vertices is joined by a subpath of length less than $`r`$ and therefore cannot be an original edge. Consequently $`Q[S]`$ contains exactly the edge $`uv`$.

Draw each path step as its diagonal across the corresponding face of $`Q`$, and close up by the edge $`vu`$. Replacing each diagonal by two edges on that face boundary gives a homotopic closed walk of odd length $`2r+1`$. Edge parity on $`Q`$ defines a mod-two cocycle because each face has even length. Its value on this closed curve is one, so the curve has nonzero mod-two homology in the projective plane. Likewise every odd cycle in $`Q`$ has nonzero class. Any two such classes have intersection number one. An odd cycle in $`Q-S`$ would miss the whole curve, since the diagonal arcs are internal to faces and the closing edge has both ends in $`S`$. This contradicts the intersection pairing. The reasoning applies to an immersed diagonal path and to $`r=1`$.

Give $`Q-S`$ its bipartition colors, color $`S-\{u\}`$ with a third color and give $`u`$ the fourth. The second small class has size $`r`$. The distance lemma bounds it by $`O(\sqrt n)`$ uniformly, including when the maximum degree grows linearly. The proof also gives a deterministic construction: form $`D`$, find shortest paths by breadth-first search, and two-color the complement of a minimizing path.

Esperet and Stehlík construct, for every integer $`k\ge2`$, a quadrangulation on $`k^2`$ vertices with minimum odd-cycle transversal size $`k`$. The union of any two color classes in a four-coloring meets every odd cycle, since the two other classes induce a bipartite graph. Thus when one class is a singleton, every other class on these examples has size at least $`k-1`$. [Esperet and Stehlík, Theorem 1.3](https://arxiv.org/pdf/1509.07716#page=2)
