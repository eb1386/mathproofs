STATUS: PROVED

# Semibent components affinely span the output space

On four bits, the cube $x\mapsto x^3$ has five semibent component labels. In the polynomial basis used by the verifier, the labels are 7, 8, 9, 11 and 13. Taking differences from 7 gives four independent binary vectors. The reason these five points fill four affine dimensions extends to every quadratic almost perfect nonlinear (APN) function in even dimension $n\ge4$.

## Question and result

Claude Carlet and Darrion Thornburgh ask in Open Problem 5.16 for a stronger lower bound on the number of semibent components of a quadratic APN function on an even number of bits. Their Corollary 5.13 gives at least $n$ when $n\ge4$ by proving that the semibent labels span the output space linearly. [Problem 5.16 and Corollary 5.13, arXiv:2608.23888v2](https://arxiv.org/html/2608.23888v2#S5.SS1)

**Theorem.** Let $V=\mathbb F_2^n$, where $n\ge4$ is even. Let $F:V\to V$ be quadratic and APN. The set $S$ of its semibent component labels affinely spans $V$. In particular, $F$ has at least $n+1$ semibent components. The four-bit cube attains the bound.

A nonzero mask $b$ labels the Boolean component $b\cdot F$. It is semibent when its largest absolute Walsh coefficient is $2^{n/2+1}$. The Walsh coefficient at $a$ is the sum over inputs $x$ of $(-1)^{a\cdot x+b\cdot F(x)}$.

## Proof

Let $\varepsilon$ be the exclude parity adjoint of $F$. Carlet and Thornburgh's Proposition 5.12 expresses every value $\varepsilon(u)$ as the sum of a subset $X_u$ of $S$ whose size is divisible by four. The proof of their Corollary 5.13 shows that the values of $\varepsilon$ span $V$. [Published inputs](https://arxiv.org/html/2608.23888v2#S5.SS1)

Suppose all of $S$ lies in the affine hyperplane $v\cdot b=c$ for some $v\ne0$. For every $u$ the dot product of $v$ with $\varepsilon(u)$ is the sum of $|X_u|$ copies of $c$. This vanishes in $\mathbb F_2$ because $|X_u|$ is even. Every value of $\varepsilon$ would then lie in the proper linear hyperplane perpendicular to $v$, contradicting its spanning property.

Every proper affine subspace is contained in an affine hyperplane, so $S$ affinely spans $V$. Fix any $b_0\in S$. The other $|S|-1$ points give differences $b-b_0$ spanning $V$, which requires $|S|-1\ge n$.

## Ten bits

Bénéteau, Goluboff, Kölsch and Vaghasiya restrict the ten-bit counts to 256, to $320-5i$ with $0\le i\le64$, or to $341-5i$ with $0\le i\le65$. The new bound requires at least 11. Across those three sets the least remaining count is **15**. This eliminates the candidate distribution (950, 10, 62, 1, 0), in order of radical dimensions 0, 2, 4, 6 and 8. Whether anyone can attain 15 in dimension ten remains open. [Ten-bit parameter restrictions, Theorem IV.6](https://arxiv.org/pdf/2510.12008v3#page=12)

## Verification

Run `python check.py` in this folder. Using exact integer arithmetic, the verifier checks every nonzero derivative and every Walsh coefficient for the cubes on four, six and eight bits. It finds respectively 5, 21 and 85 semibent components, with affine dimensions 4, 6 and 8. It also checks the ten-bit arithmetic above. [Exact verifier](check.py)

Run `lake build` at the repository root. Lean proves affine separation and the cardinality bound from the published adjoint hypotheses. The end-to-end theorem about APN functions is **not lean checked yet**. The published APN identities enter as hypotheses, and the four-, six-, eight- and ten-bit calculations run in Python. [Lean proof of the deduction](Proof.lean)
