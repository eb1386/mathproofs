STATUS: PROVED

# A 22,721,911-point rank-five witness

There is a simple matroid on 22,721,911 elements whose dual Chow polynomial has no real roots and whose dual right augmented Chow polynomial has exactly one simple real root, at $`-1`$. This sharpens the size of the explicit 436,068,361-element example in Cinna Davis's disproof of Caiolo, Ferroni and Hoster's Conjecture 7.3 and its augmented analogue. Bérczi, Coron, Eur and Li developed the coalescence construction, including affine designs and rank-metric graphs for ordinary Chow and chain polynomials. We use their intersection principle and Davis's rank-five dual flag calculation with a different affine ground set, graph family and number of auxiliary points. [Caiolo–Ferroni–Hoster, arXiv:2605.28474, Conjecture 7.3](https://arxiv.org/html/2605.28474v1) · [Bérczi–Coron–Eur–Li, arXiv:2610.17135, Sections 3 and 4](https://arxiv.org/html/2610.17135v1) · [Davis's counterexample and supporting files](https://itsdavis.com/solved-conjectures/results/caiolo-ferroni-hoster/)

The full matroid statement has a reviewed written proof. Its verification status is **exact check, not lean checked yet**. Lean certifies the size arithmetic, both exact discriminants and the real-root conclusions for the displayed polynomials. Two independent flag counts gave the same coefficients. [Exact verifier](check.py) · [Lean certificates](Proof.lean)

## Ground set and blocks

Take $`q=17`$ and $`K=\mathbb F_q[T]/(T^3+T+3)`$. The cubic has no root in $`\mathbb F_{17}`$, as 17 substitutions verify. Let $`\ell`$ extract the constant coordinate in the basis $`1,T,T^2`$. For $`a=a_0+a_1T+a_2T^2`$ with coordinate representatives $`0,\ldots,16`$, retain the $`t=4199`$ coefficients with $`a_0+17a_1+17^2a_2<t`$. Denote this set by $`A`$. Form

```math
G=\{(x,y)\in K^2:\ell(x)\ne0\},\qquad E=G\sqcup\{p_a:a\in A\}.
```

The deleted layer is an affine hyperplane. Each of the remaining $`h=16`$ layers has $`q^5`$ points, so $`|E|=16\cdot17^5+4199=22,721,911`$. Let $`Q`$ be the direct sum of the affine geometry restricted to $`G`$ and the free matroid on the $`p_a`$. The rank of a nonempty geometric set equals one plus the dimension of its affine span over $`\mathbb F_q`$.

For $`a\in A`$ and $`c,u,v\in K`$ take the block

```math
H_{a,c,u,v}=\{(x,c+ux+v x^q+a x^{q^2}):\ell(x)\ne0\}\cup\{p_a\}.
```

The unrestricted graph is an affine three-space whose first-coordinate projection is a bijection onto $`K`$. Each retained slice is an affine plane, and two such slices span the graph. The restricted graph is a rank-four flat in the geometric matroid, so the block is a rank-five flat of $`Q`$. There are $`b=tq^9=497,950,493,410,903`$ distinct blocks. Distinct polynomials have differences of degree at most $`q^2`$ and cannot agree on all $`16q^2`$ retained arguments.

With different $`a`$, an intersection has no auxiliary point. Equality of the two graph values is an affine linear equation over $`\mathbb F_q`$ and has at most $`q^2`$ solutions by the polynomial degree bound. Its unrestricted solution set is empty or an affine space of dimension at most two, giving intersection rank at most three. With the same $`a`$ the difference has degree at most $`q`$, including the possibility of a nonzero constant. The geometric intersection now has rank at most two. The single common auxiliary point raises the bound to three. In particular an independent four-set belongs to at most one block.

## Independence and flats

Define $`M`$ by retaining all $`Q`$-independent sets of size at most four and all $`Q`$-independent five-sets that are contained in no block. This family is hereditary and contains a five-set consisting of five auxiliary points. To check augmentation, the only non-inherited case is a four-set $`I`$ and an allowed five-set $`J`$. Some element of $`J`$ lies outside $`\mathrm{cl}_Q(I)`$. If every such element fails to augment $`I`$, each belongs with $`I`$ to a block. These blocks must coincide by the intersection bound. That block also contains $`\mathrm{cl}_Q(I)`$ because it is a flat. It would contain all of $`J`$, a contradiction. This proves that $`M`$ is a simple rank-five matroid.

Closure of any independent set of size at most three is unchanged, since all extensions of size at most four retain their independence. For an independent four-set in a block, its new closure is exactly that block by the same uniqueness argument. For an independent four-set outside all blocks, its closure is the old rank-four flat. Thus the old rank-four flats contained in a block are replaced by that one block. The lower intervals up through rank three are unchanged.

## Exact flag count

Write $`F(d,h',t';S)`$ for the number of chains with ranks $`S`$ in the direct sum of a rank-$`d`$ affine geometry restricted to $`h'`$ parallel layers and a free matroid on $`t'`$ points. Here $`h'=q`$ includes the full geometry. A point and the empty flat require no layer parameter. The empty chain has count one.

Consider a geometric flat of rank $`i\ge1`$ inside the rank-$`d`$ factor. Put $`D=d-1`$ and $`j=i-1`$. Write $`[D,j]_q`$ for the Gaussian coefficient counting directions of dimension $`j`$ in dimension $`D`$, with invalid indices contributing zero. In the full geometry there are $`q^{D-j}[D,j]_q`$ such flats, each a full affine geometry of rank $`i`$. In the restricted geometry, the horizontal flats occur with multiplicity

```math
h' q^{D-1-j}[D-1,j]_q \quad (j<D),
```

and with multiplicity zero when $`j=D`$. They also have full geometry. The multiplicity of transverse flats is

```math
q^{D-j}([D,j]_q-[D-1,j]_q).
```

Their induced geometry is restricted to $`h'`$ layers. The formulas follow by choosing the direction and the translate. For a transverse $`j`$-space, $`j\ge1`$, and two slices span it, so the restriction retains its rank and determines its original space uniquely. A full zero-dimensional geometry has one point. For every ambient factor there is one geometric flat of rank zero.

For $`s=\max S`$ choose the terminal geometric flat and $`s-i`$ auxiliary points. For each geometric type $`(i,h_i)`$ of multiplicity $`n_i`$ from the preceding formulas, add

```math
n_i \binom{t'}{s-i} F(i,h_i,s-i;S\setminus\{s\}).
```

Sum over $`\max(0,s-t')\le i\le\min(d,s)`$ and all types of that rank. This gives the recurrence used by the verifier. For $`S\subseteq R=\{1,2,3,4\}`$, begin with $`\alpha(S)=F(7,16,t;S)`$. Whenever $`4\in S`$, add

```math
b\left(F(4,16,1;S\setminus\{4\})-F(4,16,1;S)\right).
```

Here the first count terminates a lower chain at the new hyperplane. The second removes all old flags ending at an old rank-four flat in that block. The correction counts each such old flat once because block intersections have rank at most three. This gives every proper rank-selected flag count of $`M`$.

## From flags to roots

Put $`\beta(S)=\sum_{U\subseteq S}(-1)^{|S|-|U|}\alpha(U)`$. Write $`\beta_{i_1\cdots i_j}`$ for $`\beta(R\setminus\{i_1,\ldots,i_j\})`$. By the rank-five specialization of Caiolo–Ferroni–Hoster's dual gamma formula, with $`P_z(x)=z_0(1+x)^4+z_1x(1+x)^2+z_2x^2`$, the two polynomials are $`P_g(x)`$ and $`(1+x)P_h(x)`$, respectively. [CFH, Theorem 4.9](https://arxiv.org/html/2605.28474v1#S4.SS4)

```math
g=(\beta(R),\ \beta_1+\beta_2+\beta_3,\ \beta_{13}),\qquad h=(g_0,\ g_1+\beta_4,\ g_2+\beta_{14}+\beta_{24}).
```

The exact verifier prints these values.

~~~text
New witness: 22,721,911 points; Davis witness: 436,068,361 points.
Blocks: 497,950,493,410,903.
gamma (14166516583494412410840, 6239646023023984822814, 687066611775176582807) discriminant -179706074395414528249490243868082832924
augmented gamma (14166516583494412410840, 6242464691631896594524, 687712371018773097411) discriminant -1589408575935039670638872072598222554384
real zeros: dual Chow none; dual right augmented -1, multiplicity one
~~~

For $`x\ne-1`$ divide $`P_z(x)`$ by $`(1+x)^4`$ and set $`w=x/(1+x)^2`$. The quotient $`z_0+z_1w+z_2w^2`$ is strictly positive on the real line by the negative discriminant and $`z_2>0`$. At $`x=-1`$, $`P_z(-1)=z_2>0`$. Both quartics are strictly positive. The original quartic has no real root and the augmented quintic has the one simple root supplied by the factor $`1+x`$. Both have four nonreal roots counting multiplicity.

## Reproduce the checks

Run `python check.py` inside this folder with Python 3.9 or newer. The checker uses the standard library and counts flags without materializing the entire ground set. Run `lake build` from the repository root to check the formal certificates.
