STATUS: DISPROVED (counterexample)

# The near-bent indicator can have degree six in eight variables

Proposition 6.4 of Claude Carlet and Darrion Thornburgh's arXiv:2608.23888v2 concerns a quadratic almost perfect nonlinear (APN) map $F$ on $\mathbb F_2^n$, with $n\ge4$ even. For each linear hyperplane $H$ it claims degree $n-1$ for the Boolean indicator of those output masks $b$ for which $b\cdot F|_H$ is near-bent. In the example below $n=8$. Exactly 234 masks are near-bent, and the indicator has degree **six**. A second quadratic APN map in seven variables contradicts the assertion after Theorem 5.5 that the exclude parity adjoint vanishes only at zero. [Proposition 6.4](https://arxiv.org/html/2608.23888v2#S6) · [Definition 5.1 and the assertion after Theorem 5.5](https://arxiv.org/html/2608.23888v2#S5)

Use binary vectors encoded as integers, with coordinate zero the least significant bit, and use the ordinary binary dot product. Write $e_0$ for the first output basis vector. Let $H$ be the hyperplane perpendicular to the mask 254. Define the quadratic map by

$$
F(x)=x_0e_0+\sum c_{ij}x_ix_j.
$$

The sum runs over the 28 pairs of distinct indices from 0 through 7, with the smaller index first. The output vectors $c_{ij}$ in lexicographic order on $(i,j)$ are

~~~text
7, 13, 25, 49, 97, 193, 131, 2, 50, 47, 229, 76, 128, 4,
100, 93, 203, 152, 8, 200, 185, 151, 16, 146, 115, 32, 38, 64
~~~

This is the first eight-variable lookup table in the dataset of Christof Beierle and Gregor Leander. The displayed formula supplies the full input for reproduction. [Original dataset](https://zenodo.org/records/4738942)

Every derivative in a nonzero direction takes exactly 128 values twice each. Of the 256 restricted scalar components, 234 have maximum absolute Walsh coefficient 16, 21 have maximum 32, and the zero mask has maximum 128. Amplitude 16 is exactly the near-bent condition on the seven-dimensional hyperplane. In the Boolean algebraic normal form of the indicator, mask 95 has a nonzero coefficient of degree six. All eight coefficients of degree seven and the coefficient of degree eight vanish.

For $u=254$, the 2,667 planes of $H$ give the following counts over the 255 nonzero output values. Multiplicities 7, 9, 11, 13, 15, and 21 occur for 30, 84, 84, 42, 14, and 1 outputs respectively. All are odd. Definition 5.1 therefore gives $\varepsilon_F(254)=0$. A second witness in seven variables gives $\varepsilon_F(77)=0$. Its plane multiplicities 3, 5, 7 and 9 occur for 24, 75, 24 and 4 outputs. Its quadratic map is supplied in the verifier, from the fourth table of Beierle, Langevin, Leander, Polujan and Rasoolzadeh. [Seven-variable data](https://zenodo.org/records/22010376)

Run the standalone standard-library verifier with **python check.py** in this folder. It checks every derivative fiber and every plane count. It obtains the restricted Walsh amplitudes both from the integer Walsh transform and from the scalar polar radicals. It checks the algebraic normal form by Möbius transformation and recomputes the top coefficients by direct subset sums.


Lean checks both finite counterexamples. In seven variables it constructs the adjoint directly from Definition 5.1 and verifies its value at 77. In eight variables it checks the quadratic polynomial, the APN condition, the linear parametrization of the hyperplane and all character sums defining the 234 near-bent masks. It proves degree six by finding a nonzero degree-six coefficient and checking every coefficient of greater degree. The bit order is the same in both verifiers. The assertion after Theorem 5.5 is separate from the theorem's upper bound and from Open Problem 5.7.

Run **lake build** from the repository root to check the Lean proof.
