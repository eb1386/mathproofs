STATUS: PROVED

# Every gradient of a power of a complementary edge ideal has linear quotients

Let $`G`$ be a finite simple graph on $`n\ge2`$ vertices, with one connected component containing edges and any number of isolated vertices. Set $`I_c(G)=(\prod_{i\notin e}x_i:e\in E(G))`$. Over a field of characteristic zero, for every integer $`k\ge1`$ and $`0\le\ell\le k(n-2)`$, the minimal monomial generators of $`\partial^\ell(I_c(G)^k)`$ are weakly polymatroidal for a single variable ordering depending only on $`G`$. In particular, the gradients have linear quotients in decreasing lexicographic order and have $`k(n-2)-\ell`$-linear resolutions. This answers Ficarra's final expectation in Section 6, since Ficarra and Moradi proved that the graph condition is equivalent to linear resolution of the nonzero complementary edge ideal. [Ficarra, Definition 4.1 and final expectation](https://arxiv.org/pdf/2511.15879#page=17) · [Ficarra and Moradi, Theorem B](https://arxiv.org/pdf/2508.10354#page=3)

For the path on five vertices, each edge contributes the product of the other three variables. Squaring gives **10** degree-six monomials. Successive differentiations give **27, 38, 28, 15, 5 and 1** minimal generators. The theorem gives a linear resolution for each of these seven ideals. [Exact check](check.py)

## Generators from graph edges and singletons

A minimal generator of $`I_c(G)^k`$ has exponent vector $`k\mathbf{1}-d(R)`$, where $`R`$ is a multiset of $`k`$ graph edges and $`d(R)`$ its vertex-degree vector with multiplicities. This follows by multiplying $`k`$ prescribed generators. All products have the same degree. Taking the gradient once deletes a single copy of a letter in every possible way. After $`\ell`$ steps, $`x^v`$ is a minimal generator exactly when

```math
a=k\mathbf{1}-v=d(R)+s,\qquad |R|=k,\quad s\in\mathbb N^n,\quad |s|=\ell,\quad a_i\le k \quad(1\le i\le n).
```

The entries of $`s`$ count freely placed singletons. Conversely the bound on $`a`$ makes each deletion available in the underlying power generator. Equal exponent vectors give the same monomial. This description covers $`\ell=0`$ and $`\ell=k(n-2)`$.

Order the isolates first. Order the nontrivial component so its suffixes are connected and each vertex except the last has a larger neighbor. Reversing breadth-first traversal of a spanning tree gives such an order, and the last two vertices are adjacent. Ficarra and Moradi use this same connected-suffix order for ordinary powers. [Their Theorem 3.1](https://arxiv.org/pdf/2508.10354#page=9)

## Exchange

Take distinct generators $`x^u>_{\mathrm{lex}}x^v`$ and set $`b=k\mathbf{1}-u`$, $`a=k\mathbf{1}-v`$. At the first differing coordinate $`i`$, $`a_i>b_i`$. Since $`|a|=|b|=2k+\ell`$, there is $`h>i`$ with $`a_h<b_h`$. We will realize $`a-e_i+e_j`$ for some $`j>i`$, giving the monomial $`x_i x^v/x_j`$. If $`i`$ is isolated, its positive contribution to $`a`$ comes entirely from singletons, so move one to $`h`$. Its capacity is available since $`a_h<b_h\le k`$.

Suppose $`i`$ belongs to the nontrivial component. Choose any representations of $`a,b`$ and color their edge and singleton copies red and blue, respectively. Add a vertex $`*`$ and represent each singleton at $`x`$ by an edge from $`x`$ to $`*`$. Each color has $`k+\ell`$ edges, exactly $`\ell`$ incident to $`*`$. At each vertex pair red and blue incidences until all incidences of the less frequent color have been paired. An equal count leaves no free incidence.

Start at any unpaired red incidence at $`i`$. Traverse its copy, follow the pairing at the arrival vertex when available, and repeat until another unpaired incidence is reached. For termination, take the individual incidences as vertices of a finite auxiliary graph. Edges either join the two incidences of a copy or join a pair at a vertex. Every incidence has one edge of the first kind and at most one of the second. The component of our degree-one start is a path. The resulting alternating trail uses every participating edge copy exactly once, although it can visit an original vertex repeatedly. Its other endpoint is real because all incidences at $`*`$ are paired.

Replace in the red representation the red trail copies by the blue trail copies. At each internal visit the vertex loses one red incidence and gains one. In particular the number of singletons stays **exactly $`\ell`$**, even if the trail visits $`*`$ repeatedly. Each singleton has precisely one incidence there.

1. If the endpoint is blue at $`j`$, then $`a_j<b_j`$, hence $`j>i`$ and $`a_j<k`$. The even trail contains equally many red and blue copies. The new representation has exactly $`k`$ real edges, $`\ell`$ singletons and degree vector $`a-e_i+e_j`$.
2. If the endpoint is red at $`t`$, then $`a_t>b_t`$, so $`t\ge i`$. The odd trail contains one more red copy and the switch gives $`k-1`$ real edges, $`\ell`$ singletons and degree vector $`a-e_i-e_t`$. This holds for $`t=i`$ as well, where the two endpoint incidences are distinct. Choose a graph neighbor $`z`$ of $`t`$ with $`z>i`$. When $`t<n`$ it has a larger neighbor. When $`t=n`$, the existence of the later deficit $`h`$ forces $`i<n-1`$, since $`n`$ is also a surplus vertex. Take $`z=n-1`$. Add the real edge $`\{t,z\}`$ to restore the count $`k`$, obtaining $`a'=a-e_i+e_z`$. If $`a_z<k`$, the exchange is complete. If $`a_z=k`$, the provisional vector has $`a'_z=k+1`$. The $`k`$ real edges contribute at most $`k`$ incidences at $`z`$, because $`G`$ has no loops. There is therefore at least one singleton at $`z`$ in the new representation. Relocate it to $`h`$. Here $`h\ne z`$ since $`a_h<b_h\le k`$. The result $`a-e_i+e_h`$ satisfies every capacity.

This gives exchange at the *first* differing position for every ordered pair. Its monomial $`w=x_i x^v/x_j`$ precedes $`x^v`$, and $`w/\gcd(w,x^v)=x_i`$ divides $`x^u/\gcd(x^u,x^v)`$. The latter quotients, over all preceding $`x^u`$, generate the preceding ideal's colon by $`x^v`$. Thus the colon is generated by variables. Equigeneration gives the linear resolution. At the last gradient the ideal is the unit ideal.

The proof also allows an arbitrary fixed monomial factor $`x^\gamma`$ before differentiation. Use capacities $`c_i=k+\gamma_i`$, replace $`k\mathbf{1}-v`$ by $`c-v`$, and keep $`k`$ real edges. A provisional saturation gives $`a'_z=c_z+1>k`$, again forcing a movable singleton. This proves the same conclusion through degree $`k(n-2)+|\gamma|`$. For $`\gamma=0`$ the original statement also holds in prime characteristic $`p>k`$, since every individual surviving exponent is at most $`k`$.

## Verifications and prior work

**Linear quotients for the actual iterated gradients of ordinary powers are Lean checked.** The theorem `FicarraGraphExchange.connected_graph_gradient_colons` constructs one variable ordering for any finite simple graph with a single component containing edges. For every power and every derivative order through its total degree, it identifies the actual iterated polynomial gradient with an equigenerated monomial ideal and proves that each lexicographic colon is generated by variables. `FicarraGraphExchange.fixed_factor_gradient_colons` proves the additional fixed-monomial result for the chosen order. The written proof invokes Ficarra and Moradi’s characterization of the graph condition and the standard implication from equigenerated linear quotients to linear resolution. The prime-characteristic supplement is also written. From the repository root, run `lake build`. [Lean proof](Proof.lean)

The accompanying verifier constructs the actual ordinary power monomials and repeatedly deletes letters. It tests weak exchange by grouping generators with the same prefix. A second routine pairs colored individual incidences and executes the proof literally, checking the auxiliary degree, the case-dependent intermediate number of real edges, and the resulting exponent vector. Two disjoint edges provide a negative control. All branches, including coincident endpoints, revisits to $`*`$, and provisional saturation, occur on rerun. [Exact controls](check.py)

Run Python 3 with the options and relative path below. For powers one through three it checks all admissible labelings of all eligible graphs of orders two through five, isolated vertices included. The numbers of graphs are 1, 4, 25 and 340. They give 3, 36, 375 and 7,140 layers respectively. Among 25,000 generated pairs, 248 switches need the saturated-position repair and 2,363 visit $`*`$ at least twice.

    python -I -B ficarra-complementary-powers/check.py

The optional seven-vertex test checks the ordinary power generators and every gradient for powers one through three on all 853 connected isomorphism types in the NetworkX graph atlas. It validated 28,149 layers comprising 13,247,179 generators counted separately by graph, power and layer. One connected-suffix ordering per seven-vertex graph was tested.

    python -I -B ficarra-complementary-powers/check.py --atlas-seven

Ficarra's Theorem 4.2 establishes differential linearity in power one. Ficarra and Moradi establish linear quotients without differentiating in all powers. Their proof uses an auxiliary universal vertex, a primitive even walk, the connected-suffix order and an edge appended at a red endpoint. The proof above adapts those ideas to bounded degree vectors with prescribed singletons. It uses a free singleton precisely when a proposed exchange exceeds a capacity. Searches for weak polymatroidality of complementary edge powers, lower shadows, and the stated expectation located the original formulation and those antecedents. Historical priority beyond the searches remains unverified. [Ficarra, Theorems 4.2 and 6.1](https://arxiv.org/pdf/2511.15879) · [Ficarra and Moradi, connected-suffix and even-walk argument](https://arxiv.org/pdf/2508.10354#page=9)

A second reviewer independently checked the colored trail, both count constraints, the real endpoint when the trail traverses the auxiliary vertex, coincident terminal labels, and the availability of a singleton after provisional overflow. Hibi and Seyed Fakhari's result on the highest nonzero bounded power of an edge ideal is a related polymatroidality theorem. Here the real-edge and singleton counts are separately fixed before taking the complementary exponents. [Hibi and Seyed Fakhari](https://arxiv.org/abs/2502.01768)
