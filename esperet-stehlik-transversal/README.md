STATUS: DISPROVED (counterexample)

# An odd-cycle transversal on seven vertices

Louis Esperet and Matěj Stehlík proposed in §4 of *The width of quadrangulations of the projective plane* that their bound should extend to every 4-chromatic graph on $n$ vertices with no two vertex-disjoint odd cycles. In integer form the upper bound on the number of vertices needed to meet all odd cycles is $\lfloor(1+\sqrt{16n-15})/4\rfloor$. This is the unnumbered proposal immediately before Theorem 4.2. The authors prove Theorem 4.2 under the additional assumption of vertex criticality. [Original article, arXiv:1509.07716, p. 8](https://arxiv.org/pdf/1509.07716v2#page=8)

Take the complete graph on vertices $0,1,2,3,4$. Replace the edge $01$ with the path $0,5,6,1$. The four vertices $0,2,3,4$ form a clique. The color classes $\{0,1\},\{2,5\},\{3,6\},\{4\}$ show that exactly four colors suffice. Every odd cycle uses at least three of the five original vertices, so any two intersect.

Deleting $2,3,4$ leaves a path. If two original vertices are deleted, the three surviving original vertices give a triangle or a triangle with one edge replaced by the length-three path. If either new vertex is deleted, at least four original vertices survive, and among them is a triangle avoiding edge $01$. Thus the minimum transversal has size three. The stated bound permits two. Deleting vertex $5$ leaves a four-clique, which explains why the graph satisfies the hypotheses of the proposed extension and falls outside the authors’ vertex-critical theorem.

The exact verifier prints `n = 7, chromatic number = 4, transversal = 3, proposed bound = 2`. It enumerates colorings, vertex deletions and all simple odd cycles without additional Python packages. Run `python check.py` in this directory and `lake build` at the repository root. Lean checks the negation of the original extension on finite simple graphs. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

Found with GPT-6 (Codex).
