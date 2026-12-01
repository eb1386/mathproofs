STATUS: PROVED

# The even-degree Dickson square images have two difference counts

In the field of 81 elements, this construction marks 40 points. Translate those points by any nonzero field element. The two copies overlap in 19 points if the shift is marked and in 20 otherwise. The same two-count rule holds in every even degree covered by Ding, Pott and Wang’s question.

Let $`m\ge2`$ be even with $`3\nmid m`$, let $`q=3^m`$, and choose any $`u\ne0`$ in $`K=\mathbb F_q`$. Define

```math
f(y)=D_7(y,u)=y^7-u y^5-u^2 y^3-u^3 y,\qquad D=\{f(x^2):x\in K^\times\}.
```

Then $`0\notin D`$, $`-D=D`$, and $`|D|=(q-1)/2`$. For each $`t\ne0`$, the number of **ordered** pairs $`(d_1,d_2)\in D^2`$ with $`d_1-d_2=t`$ is $`(q-5)/4`$ when $`t\in D`$ and $`(q-1)/4`$ otherwise. This is exactly the Paley-type partial difference set property in the additive group of $`K`$.

Cunsheng Ding, Alexander Pott and Qi Wang established the odd-degree skew construction and reported Magma checks in even degrees 4 and 8. Item (3) of their Conclusions asks for the even-degree proof. Their Appendix A, Theorem 6 gives the predecessor of the digit inequality below in the odd-degree setting. Katz, Rojas-León and Tiep established finite monodromy for the ternary, quadratically twisted monic family with exponents 7, 5 and 1, and integrality of its Gauss-normalized traces. Katz and Tiep also treated nonzero variable leading coefficients. The argument here gives the valuation directly and derives the two difference counts from it. [Ding, Pott and Wang, Conclusions (3)](https://arxiv.org/pdf/1305.1831#page=12) · [Journal publication](https://doi.org/10.1002/jcd.21421) · [Katz, Rojas-León and Tiep, Theorems 31.4 and 31.6](https://web.math.princeton.edu/~nmk/krlt_spor_revision_v5.pdf#page=122) · [Katz and Tiep, Corollary 11.2.6](https://web.math.princeton.edu/~nmk/kt18final.pdf#page=316)

**Full theorem verification — exact check, not lean checked yet.** The proof follows below. Lean verifies the inequality on each digit transition and its sum around any closed sequence. The standalone Python verifier checks the transitions and all nonzero shifts for a square and a nonsquare parameter in each of degrees 2, 4, 8 and 10. In the two smallest fields it also counts the ordered differences directly. [Python verifier](check.py) · [Lean source](Proof.lean)

## Proof

**1. Encode membership by a sign.** The first-kind Dickson permutation criterion for nonzero $`u`$ is $`\gcd(7,q^2-1)=1`$. The order of 9 modulo 7 is 3, so the assumed condition on $`m`$ makes $`f`$ a permutation. It is odd and fixes zero. Let $`\eta`$ be the quadratic character on $`K^\times`$, extended by zero at zero, and set $`\sigma(f(y))=\eta(y)`$. Thus $`\sigma`$ is 1 on $`D`$ and −1 on its nonzero complement. Exactly half the nonzero points are marked. Since $`q\equiv1\pmod4`$, −1 is a square and $`\sigma(-x)=\sigma(x)`$. This also gives $`-D=D`$. [Permutation criterion and the Dickson polynomial, §2](https://arxiv.org/pdf/1305.1831#page=3)

**2. A ternary digit inequality.** Write $`n=q-1`$, $`H=n/2`$, and let $`w(U)`$ denote the digit sum of the representative $`0\le U<n`$ in base three. For residues satisfying $`7U+5V+W\equiv H\pmod n`$ we claim

```math
w(U)+w(V)+w(W)\ \ge\ m.
```

Let $`u_i,v_i,w_i`$ be their ternary digits in position $`i`$, indexed cyclically from the least significant digit. All $`m`$ digits of $`H`$ are one. With $`b_i=7u_i+5v_i+w_i-1`$, the integer $`\sum_i b_i3^i`$ is divisible by $`n`$. Each rotation has the same divisibility, since 3 is invertible modulo $`n`$ and $`3^m\equiv1\pmod n`$. Define the integer carries

```math
c_i=\frac1n\sum_{j=0}^{m-1}b_{i+j}3^j.
```

The bounds $`-1\le b_i\le25`$ and $`\sum_{j=0}^{m-1}3^j=n/2`$ give $`0\le c_i\le12`$. Subtracting adjacent rotated sums gives the equation

```math
7u_i+5v_i+w_i+c_i=1+3c_{i+1}.
```

In carry order 0 through 12 let $`h=(-2,-1,-2,-1,0,-1,0,0,0,0,0,0,0)`$. For each of the 117 transitions satisfying the equation, the digit cost obeys

```math
u_i+v_i+w_i\ \ge\ 1+h(c_{i+1})-h(c_i).
```

This finite check consists of choosing the incoming carry and three digits, dividing $`7u_i+5v_i+w_i+c_i-1`$ by three, and checking the inequality whenever the quotient is integral. The outgoing carry is that quotient. Summing the inequalities over the cycle cancels the potentials and proves the claim. Both accompanying files verify this certificate. [Python](check.py) · [Lean](Proof.lean)

**3. Bound the character sums.** Write $`\psi(z)=\exp(2\pi i\,\mathrm{Tr}_{K/\mathbb F_3}(z)/3)`$ and define $`S_t=\sum_x\sigma(x)\psi(tx)`$. Substitution of $`x=f(y)`$ gives

```math
S_t=\sum_{y\ne0}\eta(y)\psi(Ay^7)\psi(By^5)\psi(Cy),\quad
A=t,\quad B=-tu,\quad C=(-tu^2)^{3^{m-1}}-tu^3.
```

The cubic term becomes linear inside the trace because $`\mathrm{Tr}(c y^3)=\mathrm{Tr}(c^{3^{m-1}}y)`$. Choose a prime over three in $`\mathbb Q(\zeta_n,\zeta_3)`$. Let $`\omega`$ be the Teichmüller character lifting field elements at that prime, and normalize its additive valuation by $`v(\zeta_3-1)=1`$, so $`v(3)=2`$. For $`a,z\ne0`$, multiplicative Fourier inversion gives

```math
\psi(az)=\frac1n\sum_{j=0}^{n-1}g(\omega^{-j})\omega^j(az),\qquad
g(\omega^{-j})=\sum_{x\ne0}\omega^{-j}(x)\psi(x).
```

Stickelberger's Gauss-sum formula gives $`v(g(\omega^{-j}))=w(j)`$ for $`0<j<n`$. At $`j=0`$ the Gauss sum is $`-1`$, of valuation zero. The denominator $`n`$ is a unit. If a coefficient vanishes, its exponential factor is the constant 1 and its only frequency is zero with valuation zero. [Ding, Pott and Wang, Theorem 1](https://arxiv.org/pdf/1305.1831#page=4)

Expand all three factors. Since $`\eta=\omega^H`$ and $`-H\equiv H\pmod n`$, multiplicative orthogonality leaves only triples satisfying $`7U+5V+W\equiv H\pmod n`$. Each surviving summand has valuation at least $`m`$ by step 2. Thus $`v(S_t)\ge m`$.

**4. Recover the exact overlaps.** The signs sum to zero, so $`S_0=0`$. Every $`S_t`$ lies in $`\mathbb Z[\zeta_3]`$ and is real by the even symmetry of $`\sigma`$. Hence it is an integer. For $`t\ne0`$, all nonzero signs are one modulo two and additive orthogonality gives $`S_t\equiv\sum_{x\ne0}\psi(tx)=-1\pmod{2\mathbb Z[\zeta_3]}`$. In particular $`S_t\ne0`$. Its valuation now implies the integer $`3^{m/2}`$ divides $`S_t`$, so $`|S_t|^2\ge q`$.

Parseval’s identity gives $`\sum_{t\ne0}|S_t|^2=q\sum_x|\sigma(x)|^2=q(q-1)`$. There are exactly $`q-1`$ terms, each at least $`q`$, so every one is exactly $`q`$. For $`t\ne0`$ the transform of the indicator of $`D`$ is $`r_t=(-1+S_t)/2`$, since $`2\,1_D=1_{K^\times}+\sigma`$. Consequently $`r_t^2+r_t=(q-1)/4`$.

Let $`N(t)`$ count the ordered pairs with difference $`t`$. Its Fourier transform is the squared absolute value of the indicator transform. With $`\mu=(q-1)/4`$, the function $`\mu\,1_{\{0\}}+\mu\,1_K-1_D`$ has transform $`\mu-r_t=r_t^2`$ at every nonprincipal character. At the principal character its transform is $`\mu(1+q)-|D|=|D|^2`$, as required. Fourier inversion identifies this function with $`N`$. At a nonzero shift it has value $`\mu-1`$ on $`D`$ and $`\mu`$ elsewhere, proving the theorem.

## Reproduction

From the repository root, run the following commands. Python 3 uses only its standard library.

```text
python dickson-seven-even/check.py
python -O dickson-seven-even/check.py
lake build
```
