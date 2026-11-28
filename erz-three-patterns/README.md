STATUS: PROVED

# Big descents with three or more forbidden triples

Problem 4.2 of Sergi Elizalde, Johnny Rivera Jr. and Yan Zhuang asks for the distribution of big descents on permutations avoiding at least three specified patterns of length three. A big descent is an adjacent drop of at least two. There are 42 forbidden sets and 16 distinct answers. [Authors’ question, arXiv:2408.15111, §4.1](https://arxiv.org/html/2408.15111v2#S4.SS1)

Encode a forbidden set by adding the weights $1,2,4,8,16,32$ for $123,132,213,231,312,321$, respectively. Let $B_n(t)$ sum $t^{\mathrm{bdes}}$ over the avoiders of length $n$, and put $B=\sum_{n\ge0}B_n(t)x^n$. Every case has $B_0=B_1=1$ and $B_2=2$. Formulas for $B_n$ below start at $n=3$. A pair in square brackets gives $[B_3,B_4]$ and all subsequent terms vanish.

- $7$ gives $B=(1+(1-t)x^2-(1-t)^2x^3)/(1-x-tx^2+t(1-t)x^3)$.
- $11,13,14,19,21,22,42,44,50,52$ give $B_n=2+(n-2)t$.
- $15,23,46,54$ give $B_n=1+t$.
- $25,26,28$ give $B_n=n$.
- $27,29,30,58,60$ give $B_n=2$.
- $31,62$ give $B_n=1$.
- $35,37$ give $[1+2t,t]$.
- $38$ gives $B_n=1+(n-1)t$.
- $39$ gives $[2t,t]$.
- $41,49$ give $[2+t,1]$.
- $43,45,51,53$ give $[1+t,0]$.
- $47,55$ give $[t,0]$.
- $56$ gives $B=1/(1-x-x^2)$.
- $57$ gives $[2,1]$.
- $59,61$ give $[1,0]$.
- $63$ gives $[0,0]$.

## Why the formulas hold

At least one of $132,213,231,312$ is forbidden. In a $132$-avoider, every entry left of the largest exceeds every entry to its right. Append the largest to the left portion by a direct sum, then append the right portion by a skew sum, skipping empty portions. This constructs every such permutation recursively from singletons. Diagram symmetries take these two sums to sums of the same two kinds and carry $132$ to the other three patterns. Hence the construction covers every relevant class. To make it unique, split at the shortest proper initial segment that contains either all the smallest values or all the largest. The two types cannot coexist. For the chosen type the first child admits no split of that type, and this condition is also sufficient for the split to be shortest.

For each child record its split type, which pair and triple patterns occur, whether it starts with its maximum and whether it ends with its minimum. A crossing triple uses a pair in one child. At a direct join increasing pairs give $123$, a left decreasing pair gives $213$ and a right decreasing pair gives $132$. At a skew join decreasing pairs give $321$, a left increasing pair gives $231$ and a right increasing pair gives $312$. Discard profiles with more than three observed triples. All parents containing such a child are ineligible.

Internal big descents survive because each child occupies an interval of values. A direct join adds no big descent and makes both endpoint flags false. A skew join retains the left first flag and the right last flag. Its boundary drop is $|b|+a_{\rm last}-b_{\rm first}$ for children $a,b$ in one-based coordinates, and equals one precisely when the left last entry is minimal and the right first entry is maximal.

The singleton seeds the finite grammar. For each reachable profile $p$, let $F_p$ count its nonempty permutations. A canonical join with children $a,b$ and increment $\delta$ contributes $t^\delta F_aF_b$; the singleton contributes $x$. This gives 38 equations with 100 ordered joins. Their solution with zero constant terms is unique because a product coefficient at degree $n$ only needs smaller degrees from its factors.

Use the common denominator $D=(1-x)^2(1-x-x^2)(1-x-tx^2+t(1-t)x^3)$. The verifier calculates candidate numerators $N_p$ from thirteen initial degrees, then checks the untruncated identities

$$D N_p=[p\text{ is the singleton}]\,xD^2+
\sum_{(a,b,\delta)\to p}t^\delta N_aN_b.$$

It also verifies zero constant terms for all numerators. Since $D(0,t)=1$, uniqueness gives $F_p=N_p/D$ at every degree. For each forbidden set, sum the compatible profiles and restore the empty permutation. Cross-multiplication proves each displayed answer and distinguishes all sixteen fractions. Simion and Schmidt gave the unweighted enumerations. [Simion and Schmidt, 1985](https://doi.org/10.1016/S0195-6698(85)80052-4)

## Verification

Run `python check.py` in this directory and `lake build` at the repository root. The Python verifier uses the standard library and prints `42 forbidden sets, 16 distinct distributions`. It also checks all permutations through length eight directly. Lean verifies the polynomial identities over any commutative ring and uniqueness of the power series solution. The correspondence from permutations to profiles has an independently reviewed written proof. The full combinatorial theorem carries the label **exact check, not lean checked yet**.

Found with GPT-6 (Codex).
