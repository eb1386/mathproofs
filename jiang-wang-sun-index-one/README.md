STATUS: PROVED

# Nine factors are optimal in the 64-run strength-two-plus design

A factor in this example takes 16 possible values, grouped into four coarse levels. Read one factor at full resolution and another at coarse resolution. All 64 combinations must occur exactly once for **each ordered pair** of different factors. Nine factors fit. Ten would require 120 coarse matches across 33 rows with a sum of squares of 390. Even the most even split gives 444.

Jiang, Wang and Sun constructed a 64-run array with nine factors in Example 2.2 and Table 1, and ask in their conclusion for tight upper bounds. The construction is theirs. We establish its optimality among all arrays satisfying the ordered mixed-cell condition. [Original paper](https://doi.org/10.1007/s11425-023-2300-6)

**FULL PROOF.** More generally, with $s^3$ runs, $s^2$ levels, coarse alphabet size $s$ and one run per ordered mixed cell, the number of factors $m$ satisfies $(m-1)^2\le s^3$. The integer bound is attained at every square prime-power alphabet, as well as at $s=2,3,5$. For different coarse and fine alphabet sizes $c,f\ge2$, the same proof gives $(m-1)^2\le c^2 f$. These are index-one statements. The paper's 54-run ternary example has index two.

The exact 64-run optimum, every square prime-power optimum and the general rectangular upper bound are **Lean checked**. The main theorem `maximum_width_sixty_four` takes the maximum over all arrays with the required ordered projections. It proves existence from a concrete nine-factor witness as well as the upper bound. The theorem `maximum_width_square_prime_power` gives the greatest attainable width for every square prime-power alphabet. Eleven axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

From this folder run `python check.py`. From the repository root run `lake build`. To include the printed 64-run design, install `pypdf` and add `--paper-pdf PATH` to the checker command, using Jiang, Wang and Sun’s publisher PDF. Their paper has no located arXiv identifier.

```text
120 matches across 33 rows: required square sum 390, minimum 444
hermitian: s=4, runs=64, factors=9, ordered grids=72, each cell occurs once
jiang-wang-sun table 1: s=4, runs=64, factors=9, ordered grids=72, each cell occurs once
```

## Proof

Let $c,f\ge 2$. Factor $i$ has a coarse digit and a fine digit with $c$ and $f$ possible values respectively. There are $N=c^2 f$ runs. For every ordered pair $i\ne j$ every triple consisting of the two digits of $i$ and the coarse digit of $j$ occurs once. We may take $m\ge 2$, since the desired upper bound holds at widths zero and one.

Fix a run. For each other run let $h$ count its agreements with the fixed run in coarse digits. Agreement in both digits of one factor gives exactly one coarse agreement: a second coarse agreement would repeat an ordered mixed cell. There are $c-1$ such other runs per factor by counting the possible coarse digits of another factor. These $m(c-1)$ runs are disjoint across the factors.

The fixed run has $cf-1$ other runs agreeing at any specified coarse digit, and $f-1$ agreeing at two specified coarse digits. Both counts are marginals of an ordered mixed grid. Double-counting the agreeing factors and ordered pairs of agreeing factors gives the sums of $h$ and $h(h-1)$. Remove the $m(c-1)$ runs identified above, each with $h=1$. The number of remaining runs and their two moments are

$$
R=c^2f-1-m(c-1),\qquad S=mc(f-1),\qquad T=m(f-1)(m+c-1).
$$

Cauchy–Schwarz gives $RT-S^2\ge 0$. Direct expansion gives

$$
RT-S^2=m(f-1)(c-1)\bigl(c^2 f-(m-1)^2\bigr).
$$

All three factors outside the parentheses are positive. This proves the bound for arbitrary arrays. Integrality gives more: writing $S=aR+b$ with $0\le b<R$, the smallest possible sum of squares is $(R-b)a^2+b(a+1)^2$. This follows by transferring one unit from a larger entry to a smaller one whenever they differ by at least two. Equivalently, sum $(h-a)(h-a-1)\ge0$ over the remaining rows.

For $c=f=4,m=10$ the residual counts are $R=33,S=120,T=390$. The minimum is $12\cdot3^2+21\cdot4^2=444$. Discarding factors preserves each mixed grid, so this also rules out every width above ten. Jiang, Wang and Sun's Table 1 realizes nine; their matrix has been read from both printed blocks and its 72 ordered projections checked. [Jiang, Wang and Sun, Table 1 and conclusion](https://doi.org/10.1007/s11425-023-2300-6)

## Attainment at square prime powers

Write $s=t^2$, with $t$ a prime power. Over the field with $s$ elements let $\bar x=x^t$. Use the affine points $P=(x,y,1)$ satisfying $x\bar x=y+\bar y$, together with $P_\infty=(0,1,0)$. There are $t^3+1$ projective points: the trace map onto the subfield of size $t$ is linear and onto with kernel of size $t$. It is nonzero since $X^t+X$ cannot vanish at all $t^2$ elements. This is the classical Hermitian unital.

Choose $D_P=(1,\bar x,0)$ for an affine point and $D_\infty=(1,0,0)$. The line spanned by $P,D_P$ contains no other chosen point. At infinity this follows from the last coordinate. In the affine chart another point on this line would have coordinates $(x+v,y+\bar x v)$. Substitution into the Hermitian equation yields $v\bar v=0$, so $v=0$. The line’s point at infinity is $D_P$, different from $P_\infty$. Consequently $P,D_P,Q$ are linearly independent for every two distinct chosen points $P,Q$.

Index runs by $r\in\mathbb F_s^3$. Give factor $P$ digits $(P\mathbin{\cdot}r,D_P\mathbin{\cdot}r)$. The ordered triple for $P,Q$ is an invertible linear transformation of $r$, so every mixed cell occurs exactly once. The number of factors is $t^3+1=1+\sqrt{s^3}$. The use of tangents in this lower bound is classical finite geometry. The upper bound above counts rows and requires no assumed linear structure. [Background on unitals and tangents](https://web.mat.upc.edu/simeon.michael.ball/partiality.pdf)

The general theorem and its Hermitian construction have been verified together in Lean. [Formal maximum](Proof.lean)

## Three small prime alphabets

In the projective plane over a field of prime order $s$, take all points on the three coordinate sides except their vertices. This gives $3(s-1)$ points. For a point $P$ on one side choose the opposite vertex as $D_P$. The line joining them contains no other selected point, as its intersections with the other two sides coincide at the opposite vertex. The same dot-product construction therefore realizes $3(s-1)$ factors. For $s=2,3,5$ these widths are 3, 6 and 12, exactly $1+\lfloor\sqrt{s^3}\rfloor$. At $s=11$, the integer moment test rules out 37 factors even though the real square-root bound alone permits them. [Exact verifier](check.py)
