STATUS: PROVED

# How the nonreal zeros of parking-function excedance polynomials approach 1

A labelled parking word is a word $`w\in\{1,\ldots,n\}^n`$ whose sorted letters satisfy $`b_j\le j`$. Its number of strict excedances is $`X_n(w)=|\{i:w_i>i\}|`$. Let $`P_n(t)=\sum_w t^{X_n(w)}`$. In an unnumbered 2026 SymCat conjecture, Per Alexandersson proposed that every $`P_n`$ is real-rooted and consecutive polynomials interlace. Cinna Davis's project already disproved this at length 17. The result here determines the eventual behavior of the nonreal zeros. [Alexandersson's statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#openProblemsWords) · [Davis's length-17 proof and exact certificate](https://github.com/1337isnot1337/solved-conjectures/tree/23c9001e01a0af59f2d4899f45cdf72dad67e0af/results/alexandersson-parking-excedance)

**Theorem.** For each positive integer $`m`$ there are constants $`C_m`$ and $`N_m`$ such that every $`n\ge N_m`$ has at least $`m`$ distinct nonreal zeros of $`P_n`$ within $`C_m/\sqrt n`$ of $`1`$. For all sufficiently large $`n`$, the closest zeros to $`1`$ are exactly one simple conjugate pair $`\zeta_n^\pm`$. If $`B`$ is the area under a standard Brownian excursion of duration one and $`L(z)=\mathbb E e^{-zB}`$, then

$$
\sqrt n(\zeta_n^\pm-1)\longrightarrow z_\pm,
\qquad
\sqrt n\min_{P_n(\zeta)=0}|\zeta-1|\longrightarrow \rho=|z_\pm|.
$$

Here $`z_\pm`$ are the two zeros of $`L`$ in $`|z|<17`$. Each is simple and lies within $`10^{-10}`$ of $`-10.2242345616069\pm12.8081874189490i`$, respectively. In particular $`16.3885520204<\rho<16.3885520207`$. The existence proof gives no explicit $`N_m`$.

Exact Sturm counts found zero nonreal roots at lengths 1 through 16, two at 17 through 29, four at 30 through 43, six at 44 through 54 and eight at length 55. These counts are for distinct roots.

The error in each nearest-root approximation is quantitative. For either limiting root z, the corresponding zero is 1+z/√n+O(log(n+1)/n). The proof below also gives a uniform rate on each fixed complex disk for the normalized transform.

## Reproduce the checks

For the full theorem the verification status is **exact check, not lean checked yet**. The asymptotic claims have a written proof below. The Python verifier uses integer and rational arithmetic for finite counts and rigorous ball enclosures for the analytic certificate. The Lean file proves the finite coupling identity and its exact conditional mean. [Python verifier](check.py) · [Lean proof](Proof.lean)

In the directory containing these three files, run

```sh
python -m pip install python-flint==0.9.0
python check.py
```

At the repository root run `lake exe cache get` to fetch the pinned Mathlib binaries, then `lake build`. The build prints the axioms of `excedance_coupling` and `mean_hits`. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

## The limiting law

Draw $`b`$ by sorting a uniform parking word. Independently draw a uniform permutation $`\sigma`$ and set $`w_i=b_{\sigma(i)}`$. Given $`b`$, all distinct rearrangements appear with equal probability since every one has the same multiplicity of labelled shuffles. The resulting word is uniform. Put $`A=\sum_j(j-b_j)`$, and let $`D`$ count the indices with $`b_{\sigma(i)}\le i<\sigma(i)`$. Then $`X_n=\mathrm{exc}(\sigma)-D`$. The board of allowed hits $`(i,j)`$ for $`D`$ has $`A`$ cells, each hit with probability $`1/n`$. Here $`c_n=(n-1)/2`$ is the mean of the uniform permutation excedance count. A pair of distinct cells with different rows and columns is hit with probability $`1/[n(n-1)]`$. Other pairs cannot be hit together. For $`n\ge2`$ this gives

$$\mathbb E(D\mid b)=A/n,\qquad
\mathbb E[D(D-1)\mid b]\le A^2/[n(n-1)],\qquad
\mathrm{Var}(D\mid b)\le A/n+(A/n)^2/(n-1).$$

The total parking displacement is exactly $`A`$ since the final positions sum to $`n(n+1)/2`$. The parking displacement limit gives $`A/n^{3/2}\Rightarrow B`$. On $`A\le Hn^{3/2}`$, conditional Chebyshev bounds the chance that $`|D-A/n|>\varepsilon\sqrt n`$ by $`(H/\sqrt n+H^2/(n-1))/\varepsilon^2`$. The complement has arbitrarily small limiting probability as $`H`$ grows. Consequently $`(D-A/n)/\sqrt n\to0`$ in probability. Let $`G`$ have the centered normal law of variance $`1/12`$. The classical Eulerian central limit theorem gives $`(\mathrm{exc}(\sigma)-c_n)/\sqrt n\Rightarrow G`$. Independence of $`\sigma`$ and $`b`$ gives independence in the joint limit. Consequently $`(X_n-c_n)/\sqrt n\Rightarrow G-B`$ by Slutsky’s theorem. [Chassaing–Marckert](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v8i1r14/pdf/#page=9) · [Diaconis–Hicks](https://doi.org/10.1016/j.aam.2017.05.004) · [Eulerian central limit theorem](https://www.math.iitb.ac.in/~krishnan/eulerian-clts-joc.pdf)

## Convergence at complex arguments

Put $`Y_n=(X_n-c_n)/\sqrt n`$ and $`M_n(z)=\mathbb E e^{zY_n}=e^{-c_nz/\sqrt n}P_n(e^{z/\sqrt n})/P_n(1)`$. Conditional on $`b`$, reveal the values of $`\sigma`$ successively. Two options for the next value give a bijection between completions by swapping these two labels. At most two positions change their excedance indicators. The resulting Doob martingale has absolute increments bounded by two. Azuma's inequality provides a uniform Gaussian tail bound on $`(X_n-\mathbb E[X_n\mid b])/\sqrt n`$. Its conditional mean before scaling is $`c_n-A/n`$.

To bound the fluctuations of this conditional mean, start with $`n`$ independent preferences uniform on $`n+1`$ circular spaces. Rotate their values so that the single vacancy after parking becomes $`n+1`$. The rotated preferences never requested or passed the final vacancy, hence form an ordinary parking word. Every simultaneous rotation of a fixed word has the correspondingly rotated vacancy. Each orbit has $`n+1`$ members, exactly one of which has vacancy $`n+1`$. This gives the uniform law on ordinary parking words.

For each $`0\le j\le n+1`$, let $`N_j`$ count the unrotated preferences at most $`j`$. Set $`S_j=N_j-j`$ and $`U=\max_j|N_j-nj/(n+1)|`$. The partial sums after rotation are differences of two $`S_j`$, with an extra $`-1`$ when crossing the end since $`S_{n+1}=-1`$. Their maximum is at most $`2U+2`$. The area of the ordinary word equals the sum of its first $`n`$ partial sums by counting how many summands contain each letter. Thus $`A\le n(2U+2)`$. The Dvoretzky–Kiefer–Wolfowitz inequality gives $`\Pr(U>s\sqrt n)\le2e^{-2s^2}`$, obtained for the discrete law as well by rounding continuous uniform draws. It follows that $`\Pr(|Y_n|>s)\le C e^{-cs^2}`$ with absolute positive constants, and the same type of tail holds for $`A/n^{3/2}`$. [Massart’s empirical distribution inequality](https://doi.org/10.1214/aop/1176990746) · [Circular parking construction](https://doi.org/10.1016/j.aam.2017.05.004)

These bounds give $`\sup_n\mathbb E e^{R|Y_n|}<\infty`$ for every fixed $`R`$. The functions $`M_n`$ are therefore locally bounded. On the imaginary axis, convergence in law identifies their limit as the characteristic function of $`G-B`$. The excursion-area tail likewise passes to $`B`$, making $`L`$ entire with $`|L(z)|\le C'\exp(C'(1+|z|^2))`$. By the normal-family and identity theorems, the unique possible locally uniform limit on the entire plane is $`e^{z^2/24}L(z)`$.

## Infinitely many zeros and the nearest zero

$`L`$ is strictly positive on the real line and $`L(0)=1`$. Suppose it had finitely many zeros. Hadamard factorization for an entire function of order at most two would give $`L(z)=Q(z)e^{a z^2+b z}`$ with $`Q`$ a real polynomial normalized by $`Q(0)=1`$. Its roots occur in conjugate pairs. Choosing $`Q`$ positive on the real line makes the exponent real there after fixing its value at zero, so $`a,b`$ are real. On $`z=it`$ the function is the characteristic function of $`-B`$. If $`a<0`$ it is unbounded. If $`a=0`$, boundedness forces $`Q`$ constant and the random variable deterministic. But $`B`$ has variance $`5/12-\pi/8>0`$. If $`a>0`$, Fourier inversion gives a finite linear combination of derivatives of a shifted Gaussian density. This function is real analytic and cannot vanish on an open half-line without vanishing everywhere. The law of $`-B`$ is supported on the nonpositive half-line and has mass one. This rules out all three cases. Thus $`L`$ has infinitely many distinct zeros. [Excursion-area moments](https://arxiv.org/abs/0704.2289) · [Hadamard factorization](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2018/04/complex.pdf)

Choose disjoint small disks about $`m`$ distinct zeros of $`L`$, disjoint from the real axis and with zero-free boundaries. By local uniform convergence and Rouché’s theorem, each contains zeros of $`M_n`$ for all sufficiently large $`n`$, with the corresponding total multiplicity. On a fixed bounded region the exponential $`z\mapsto e^{z/\sqrt n}`$ is eventually injective and maps nonreal points to nonreal points. The zeros so obtained are zeros of $`P_n`$ at distance $`O_m(1/\sqrt n)`$ from $`1`$.

## Taylor coefficients and uniform error

Svante Janson gives the Takács moment recurrence in (6)–(7). Write $`s_j=2^{3j}K_j`$. For $`j\ge2`$ the coefficients used in our implementation satisfy

$$
s_1=1,\qquad s_j=2(3j-4)s_{j-1}+\sum_{h=1}^{j-1}s_hs_{j-h}.
$$

Set $`a_j=\mathbb E B^j/j!`$. Then $`a_0=1`$, and for $`j\ge1`$, $`a_j=s_j f_j`$, where $`f_1=\sqrt{2\pi}/4`$, $`f_2=1/24`$, and

$$
 f_{j+2}=f_j/[16(3j-1)(3j+1)(3j+3)].
$$

The formula follows by applying the Gamma recurrence three times to (6). The verifier constructs $`p(z)=\sum_{j=0}^{1200}a_j(-z)^j`$. [Janson, pp. 84–85](https://arxiv.org/pdf/0704.2289#page=5)

The empirical-process area bound above gives $`\Pr(B>x)\le2e^{-x^2/2}`$ for $`x>0`$. Indeed the finite-sample upper bound is $`A/n^{3/2}\le 2U/\sqrt n+2/\sqrt n`$, with $`\Pr(U>s\sqrt n)\le2e^{-2s^2}`$; pass to the weak limit. Integration of the tail gives

$$
 a_j R^j\le b_j=\frac{2\cdot2^{j/2}\Gamma(1+j/2)R^j}{j!},\qquad
 b_{j+2}/b_j=R^2/(j+1).
$$

For $`R=17`$ and $`m=1200`$, the uniform remainder $`\sup_{|z|\le R}|L(z)-p(z)|`$ is at most $`(b_{m+1}+b_{m+2})/(1-R^2/(m+2))<10^{-50}`$. The monotone ratio bounds both parity tails. [Massart](https://doi.org/10.1214/aop/1176990746)

## Global count on the radius-17 circle

Use 512 equal counterclockwise arcs. For each initial endpoint $`z`$, every point of its arc has distance at most $`w=2\pi R/512`$ from $`z`$. Bound the change in $`p`$ there by

$$
 V(z)=\sum_{h=1}^{24}\frac{|p^{(h)}(z)|}{h!}w^h
  +p(-20)\frac{(w/3)^{25}}{1-w/3}.
$$

On the circle of radius 3 centered at $`z`$, $`|p|\le p(-20)`$ by positivity of the $`a_j`$, so Cauchy's coefficient estimate proves the displayed bound for the omitted Taylor terms. At every endpoint the verifier checks $`|p(z)|>V(z)+\sup|L-p|`$. Hence $`p`$ and $`L`$ are nonzero around the whole circle and have the same zero count inside. Every arc image under $`p`$ lies in a disk centered at its first value that excludes zero. Its argument increment therefore equals the principal argument of the ratio of the endpoint values. The interval sum of those increments divided by $`2\pi`$ contains precisely one integer, namely 2. The argument principle gives two zeros counted with multiplicity.

## Isolation of both zeros

For the displayed upper center $`z_0`$ and $`r=10^{-10}`$, the verifier bounds the terms of degree at least two in the Taylor expansion of $`p`$ about $`z_0`$ by $`p(-20)(r/3)^2/(1-r/3)`$ on the circle of radius $`r`$. This again follows from Cauchy because $`|z_0|+3<20`$. The certified inequality is

$$
 |p'(z_0)|r >
 |p(z_0)|+p(-20)\frac{(r/3)^2}{1-r/3}+\sup_{|z|\le17}|L(z)-p(z)|.
$$

Rouché's theorem with the comparison function $`p'(z_0)(z-z_0)`$ gives exactly one zero in this disk. Reality of the moments gives the conjugate disk. They are disjoint and contained in $`|z|<17`$, so they exhaust the global count. The final bounds on $`\rho`$ follow from $`\big||z|-|z_0|\big|<r`$.

## Transfer of the unique nearest pair

Let $`z_+`$ denote the unique transform zero in the upper disk, and $`z_-=\overline{z_+}`$. Choose two small disjoint disks about these zeros with closures inside $`|z|<16.9`$. The rest of the closed radius-16.9 disk is zero-free after removing those disks, so local uniform convergence of the normalized transforms gives exact multiplicity one in each disk and no other zeros there for all sufficiently large $`n`$. Shrinking the disks shows that the respective lifted roots $`s_n^\pm`$ converge to $`z_\pm`$. The two polynomial roots $`\zeta_n^\pm=\exp(s_n^\pm/\sqrt n)`$ are then conjugate and satisfy $`\sqrt n(\zeta_n^\pm-1)\to z_\pm`$. Any other polynomial root as close to $`1`$ as these would have a principal logarithm $`s=\sqrt n\log\zeta`$ with $`|s|\le\rho+o(1)<16.9`$. That contradicts the two-root count and injectivity of the exponential in the bounded region for sufficiently large $`n`$. Thus the nearest polynomial roots eventually form exactly this one simple conjugate pair.

## How the finite root counts were obtained

The polynomial can be computed without enumerating $`n^n`$ words. For $`m\ge0`$, let $`S_n(m)`$ be the coefficient of $`t^m`$ in $`P_n(t)/(1-t)^{n+1}`$. Fix a sorted board $`b`$, temporarily distinguish equal letters, and allow column $`i`$ to use any of the ordinary rows $`b_i,\ldots,n`$ or any of $`m`$ extra rows. Assign distinct rows in decreasing column order. The allowed sets are nested, so there are $`\prod_{i=1}^n(m+1+i-b_i)`$ assignments.

Let $`r_\ell`$ count placements of $`\ell`$ nonattacking rooks in the ordinary cells. The same count is $`\sum_\ell r_\ell(m)_{n-\ell}`$, with falling factorials for the extra rows. Summing over $`m\ge0`$ with weight $`t^m`$ and multiplying by $`(1-t)^{n+1}`$ yields $`\sum_\ell r_\ell(n-\ell)!t^{n-\ell}(1-t)^\ell`$. In each labelled permutation, sum the weights over subsets of its ordinary hits. If it has $`q`$ ordinary hits, their total weight is $`t^{n-q}(t+(1-t))^q=t^{n-q}`$, the required excedance weight. Dividing by the factorials of the letter multiplicities gives the contribution from distinct rearrangements. This identifies $`S_n(m)`$ as the sum of the above row products divided by those factorials.

In processing preference values in increasing order, let $`h`$ be the count of earlier letters minus the count of earlier preference values. A new multiplicity $`a`$ gives height $`j=h+a-1`$ and contributes $`\binom{m+h+a}{a}=\binom{m+j+1}{j-h+1}`$. Parking is equivalent to nonnegative heights and final height zero. The checker sums the corresponding walks for $`0\le m,n\le55`$. It recovers $`[t^k]P_n(t)=\sum_{i=0}^k(-1)^i\binom{n+1}{i}S_n(k-i)`$. Removing the gcd with the derivative gives the square-free part. Sturm variations at $`-\infty`$ and $`+\infty`$ count its real roots, and subtraction from its degree gives the finite counts above. Literal enumeration of all parking words agrees through $`n=6`$. The conditional-moment checks cover all 196 sorted boards and 18,248 labelled parking words over $`1\le n\le6`$. The circular-orbit and area inequalities cover all 1,441 preference orbits over $`1\le n\le5`$.

## Replacing permutation hits by their mean

For a fixed sorted parking word b let A be its area, E the excedance count of an independent uniform permutation, and D the number of its hits on the A board cells. Write μ=A/n and c=(n−1)/2. For 0≤s≤1 put

$$
U_s=(E-c-(1-s)\mu-sD)/\sqrt n.
$$

The conditional mean of D is μ. Given a permutation σ and a specified board cell (i,j), swap the images at i and at the preimage of j, producing Tᵢⱼσ. Every permutation with image j at i has exactly n preimages under this operation. Thus for any function f of the permutation,

$$
\mathbb E[(D-\mu)f(\sigma)\mid b]
=n^{-1}\sum_{(i,j)\ \mathrm{on\ board}}
\mathbb E[f(T_{ij}\sigma)-f(\sigma)\mid b].
$$

Both E and D change by at most two under a transposition. For |z|≤R this bounds the absolute difference of the two exponentials for f=exp(zUₛ) by (4R/√n)exp(4R/√n)exp(R|Uₛ|). Differentiate the finite expectation of exp(zUₛ) in s. The derivative has the extra factor −z/√n. The resulting absolute bound is a constant depending on R times

$$
n^{-2}\mathbb E[A\exp(R|U_s|)]=O_R(n^{-1/2}).
$$

Indeed the previously established Gaussian tails give a uniform second moment for A/n^{3/2} and uniform exponential moments for |U₁|. The variable U₀ is a sum of the centered permutation excedance and the negative normalized area, each with uniform Gaussian tails. The first has the permutation exposure bounded-difference estimate, and the second the circular empirical-process bound. Convexity of the exponential applied to Uₛ=(1−s)U₀+sU₁ and Cauchy–Schwarz give the displayed uniform bound. Integration from zero to one shows that replacing D by μ changes the transform by O_R(1/√n). With that replacement, the area and permutation transforms factor by independence.

## The Eulerian factor

The excedance count of a uniform permutation has the same law as the integer part of the sum of n independent Uniform[0,1] variables. Indeed the volume of the unit-cube slice between successive integer sums k and k+1, found by inclusion-exclusion at the coordinate upper bounds, is the Eulerian number divided by n!. With centering c for the integer part and n/2 for the sum, their difference has absolute value at most 1/2. After division by √n, the bounded rounding error changes the exponential transform on |z|≤R by O_R(1/√n), using the uniform exponential moments of the centered sum. The transform of that sum is the nth power of sinh(z/(2√n))/(z/(2√n)). Taylor expansion at zero, with the removable value at z=0 filled in, gives exp(z²/24)+O_R(1/n).

## The area factor

Put N=n+1. In the circular construction, draw n uniform preferences by binning independent uniform variables on [0,1] in N equal intervals. Define Xⱼ as the number of draws at most j/N, less j, for 0≤j≤N. Thus X₀=0 and X_N=−1. Take r to be the first index attaining the minimum among X₀,…,X_{N−1}. Starting after the first r bins gives rotated prefix sums

$$
X_{(j+r)\bmod N}-X_r-\mathbf{1}_{j+r\ge N},\qquad 0\le j<N.
$$

They are nonnegative: an index strictly before r has integer height strictly larger than Xᵣ. Conversely any rotation with this property begins at the first minimum. Its word is a parking word. Summing these heights gives the exact area A=∑_{j<N}Xⱼ−N min_{j<N}Xⱼ−r. As in the original proof, rotation produces the uniform labelled parking word.

Let αₙ(t) be the centered uniform empirical counting process divided by √n. Then Xⱼ/√n=αₙ(j/N)−j/(N√n). The KMT coupling of Chassaing and Marckert, Theorem 4.3, puts αₙ and a standard Brownian bridge Bₙ on one space with supremum error of L² norm O(log(n+1)/√n). This follows by integrating the theorem's exponential tail. Replacing a Brownian bridge by its values on the left endpoints of these N equal subintervals costs O(√(log(N+1)/N)) in the same supremum L² norm. To see this, represent the bridge as W(t)−tW(1), use reflection and a union bound over all intervals for the within-interval Brownian increments and add |W(1)|/N. The functional integral minus minimum is 2-Lipschitz in supremum norm. The left-step version of the grid has exactly the grid mean as its integral and grid minimum as its infimum. The drift term and r/N cost at most a constant divided by √n. Thus A/(N√n) differs in L² by O(log(n+1)/√n) from the integral of Bₙ minus its minimum. Vervaat's rotation theorem identifies the latter with the area B of a standard Brownian excursion. Replacing N by n in the normalization preserves this rate by the uniform area second moment. [Chassaing and Marckert, Theorems 4.3 and 4.7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v8i1r14/pdf/)

For |z|≤R, the difference of the two Laplace transforms is at most R times the L² coupling error times the L² norm of exp(R A/n^{3/2})+exp(RB). Both exponential moments are bounded by the Gaussian tails in the original limiting proof. The permutation factor and the replacement estimate therefore give the stated rate for the full complex transform.

## Displacement of the closest roots

The certified winding calculations above give two simple closest roots, isolated from all other zeros. The earlier locally uniform limit gives one root of the normalized transforms in each of two fixed small disks for all sufficiently large n. In either disk the magnitude of the limit is at least a positive constant times the distance to its simple root, after shrinking the disk if necessary. At the zero of the approximating transform its limiting value has magnitude O(log(n+1)/√n). Hence the zero in the scaled variable differs from z by O(log(n+1)/√n). Applying the exponential map divided in the exponent by √n gives the stated displacement in the polynomial variable.
