STATUS: PROVED

# Eleven is the maximum on two Latin-square layers of order eight

Morgan and Uddin call $t$ ordered pairs of Latin squares of side eight an orthogonal collection if, for any two pairs, each ordered pair of symbols appears twice in total when corresponding squares are superimposed. At order eight the maximum is **eleven**. They constructed eleven such pairs and asked about maximality following Theorem 4.2. The following argument proves maximality even when the two refined coordinate axes have no common layer label. [Morgan and Uddin (1996), §4, Theorem 4.2, p. 1201](https://doi.org/10.1214/aos/1032526963)

## Twelve treatment factors are impossible

Take 128 rows with two refined axes and twelve extra eight-symbol treatment columns. Each full axis has sixteen levels, obtained by dividing each of eight coarse levels in two. Require each full level to occur exactly once with every coarse level of the opposite axis and every symbol of each treatment. Require each ordered symbol pair from distinct treatments to occur exactly twice. A two-layer orthogonal collection satisfies these hypotheses by refining both axes by the layer.

Fix one row. Its full level in either axis occurs in eight rows. The two sets of eight rows meet only at the fixed row, since its first full level occurs just once with the second axis's coarse level. In each set, all eight values of every treatment occur. Therefore the fourteen other rows in their union agree with the fixed row in no treatments.

There are 113 remaining rows. Let $h$ count the treatment symbols in which a remaining row agrees with the fixed row. Each of the twelve treatment symbols occurs sixteen times, including the fixed row. Each ordered pair of distinct treatment matches occurs twice, again including the fixed row. Consequently

$$
\sum h=12(16-1)=180,\qquad
\sum h(h-1)=12\cdot11(2-1)=132.
$$

Every integer $h$ satisfies $(h-1)(h-2)\ge0$. But its sum over the 113 rows would have to be $132-2\cdot180+2\cdot113=-2$. This contradiction excludes twelve. Deleting treatment columns would preserve all the hypotheses, so it excludes every larger collection as well.

## Eleven treatment factors exist

The lower bound is due to Morgan and Uddin. Here is their finite-field construction in trace notation. Take rows $(t,x,z)\in\mathbb F_2\times\mathbb F_8^2$. The grid axes are $x,z$, each refined by $t$. Use the seven treatment columns

$$
A_a=z+ax+t a^2\quad (a\in\mathbb F_8^\times)
$$

and four further columns

$$
B_b=z+b x^2\quad\bigl(\operatorname{Tr}_{8/2}(b)=1\bigr).
$$

There are four trace-one elements because the nonzero binary-linear functional $u\mapsto u+u^2+u^4$ takes the value one at $u=1$. In each fixed layer, every treatment is a Latin square. For $A_a$ the coefficient of $x$ is nonzero; for $B_b$ the squaring map is bijective and $b\ne0$. In both families the coefficient of $z$ is one. For two distinct columns in the same family, subtracting them recovers $x$ uniquely at fixed layer, then either symbol recovers $z$. Thus every symbol pair occurs once per layer.

For a cross-family pair $A_a,B_b$, their difference is $b x^2+a x+t a^2$. Put $w=bx/a$. Then $b x^2+a x=(a^2/b)(w^2+w)$. The binary-linear map $w\mapsto w^2+w$ has kernel $\{0,1\}$. Its four-element image is the trace-zero subspace, since the trace of every $w^2+w$ is zero. Under the scaling $b/a^2$, the layer offset $a^2$ becomes $b$, which has trace one. The two layers therefore fill the disjoint trace cosets, and each field value occurs exactly twice as a difference. For each contributing $(t,x)$ the requested second symbol determines $z$ uniquely. This proves the mixed-family balance.

The verifier uses $X^3+X+1$ as the field modulus. It checks all 352 individual Latin row and column permutations and all 3,520 symbol-pair cells from the 55 pairs of distinct treatment factors. The upper bound uses integral counts and applies to arbitrary entries, independent of the field construction. [Exact verifier](check.py)

## Reproduce

Run `python check.py` in this folder. Run `lake build` from the repository root. Lean proves the maximum of eleven in the original two-layer formulation and with independently refined axes. It checks the explicit 128-row design in the kernel. All seven reported theorems use only `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](Proof.lean)
