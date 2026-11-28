STATUS: PROVED

# Two non-group cubes beyond the published 16-point examples

There is a three-dimensional non-group cube of symmetric $(15,7,3)$ designs, and another of symmetric $(31,15,7)$ designs. These answer both existence questions on slide 41 of Vedran Krčadinac's 2023 Dagstuhl lecture. The reference point on that slide is the authors' 1,423 inequivalent non-group cubes of $(16,6,2)$ designs. Question 7 explicitly singles out $(15,7,3)$. Question 8 asks about larger parameters and a means of constructing them. The 31-point example gives both a larger order and a deterministic construction. In October 2024 the author again asked for the 15-point case and for any parameters different from $(16,6,2)$. [Dagstuhl, slide 41, PDF p. 93](https://web.math.pmf.unizg.hr/acco/conf/Dagstuhl-HigherDimensional.pdf#page=93) · [Later lecture, slide 52, PDF p. 132](https://web.math.pmf.unizg.hr/acco/seminars/variations.pdf#page=132) · [Krčadinac, Pavčević and Tabak, §5](https://doi.org/10.26493/1855-3974.3222.e53)

## Construction

Use the nonzero vectors of $\mathbb F_2^d$ as the labels on each of the three axes. Given a bilinear multiplication $M(x,y)$ on these vectors, mark $(x,y,z)$ when the binary dot product $M(x,y)\cdot z$ vanishes.

For $d=4$, form $M(x,y)=M_x y$. Build $M_x$ by adding the matrices indexed by the nonzero bits of $x$, from the list

    0x8421  0x3842  0x125c  0x4186

Each hexadecimal digit gives a matrix column in binary, least significant digit first. Enumerating the 15 nonzero $x$ verifies that all $M_x$ are nonsingular.

For $d=5$, write $K=\mathbb F_2[X]/(X^5+X^2+1)$ in the power basis. Let $T$ be the absolute trace from $K$ to the two-element field. Use Donald Knuth's binary presemifield multiplication

$$M(x,y)=xy+(xT(y)+yT(x))^2.$$

The five column-packed binary matrices for this multiplication, using five bits per column, are

    0x1d1d0c1  0x5a2086  0xaac114  0x1955683  0xdca8bd

The verifier derives these from the field arithmetic. This multiplication has no nonzero zero divisors. When the two inputs have trace zero their product is $xy$. When their traces differ, vanishing would force $x=y$. When both traces equal one, vanishing would give $(x/y)^2+x/y+1=0$, impossible in $K$ since 3 does not divide 31. The presemifield-to-tensor construction and both projective designs are classical. The four-dimensional pencil is specified as finite input without asserting a new semifield. [Knuth, *A class of projective planes*](https://doi.org/10.1090/S0002-9947-1965-0202041-X) · [Lavrauw, *Finite semifields and nonsingular tensors*](https://doi.org/10.1007/s10623-012-9710-6)

## Why every plane is a symmetric design

For nonzero $x$, multiplication $y\mapsto M(x,y)$ is bijective, and for nonzero $y$ the map $x\mapsto M(x,y)$ is also bijective. For fixed nonzero $z$, the form $(x,y)\mapsto M(x,y)\cdot z$ is nondegenerate on both sides because multiplication by a nonzero vector is onto. Consequently every plane in every orientation is the incidence of the nonzero vectors and the hyperplanes of $\mathbb F_2^d$. Such a hyperplane contains $2^{d-1}-1$ nonzero vectors. Two different hyperplanes have $2^{d-2}-1$ in common. This proves the parameters for all 45 planes on 15 points and all 93 planes on 31 points.

## Why no group cube represents either array

In the authors' definition there must be an axis of blocks, a group $G$, and an entry rule $[yz\in B_t]$ with a symmetric design of difference sets as the blocks $B_t$. Two distinct points are in only $\lambda$ common blocks and each point is in $k>\lambda$ blocks. Thus distinct products give distinct incidence columns $\gamma(yz)$. Independent relabelings merely replace $y,z$ by functions $r_i,c_j$ and reindex the family of blocks. For some choice of distinguished axis, the whole line table must therefore have the form $L(i,j)=\gamma(r_i c_j)$, or its transpose. This is necessary for the entire class of group cubes, including group cubes whose block design is not a single difference-set development. [Krčadinac, Pavčević and Tabak, Theorem 4.1](https://doi.org/10.26493/1855-3974.3222.e53)

Take rectangles with row and column labels $(a,b,c,d)$ and $(a',b',c',d')$. If the entries at $(a,c),(b,c),(a,d)$ agree with their primed versions, then the fourth entries must also agree in a group-derived table. Injectivity of $\gamma$ reduces this to the identity $(r_bc_c)(r_ac_c)^{-1}(r_ac_d)=r_bc_d$. The criterion is invariant under transposition. This elementary group-isotope criterion is classical. [Albert, *Quasigroups I*](https://doi.org/10.1090/S0002-9947-1943-0009962-7)

Use zero-based row and column indices in the following certificate, so that index $i$ denotes binary vector $i+1$. On every axis the comparison rectangle is $(1,0,0,1)$. The corresponding test rectangle is as follows.

| Side length | First free axis | Second free axis | Third free axis |
|---|---|---|---|
| 15 | $(0,7,7,0)$ | $(0,3,7,8)$ | $(0,5,1,3)$ |
| 31 | $(0,17,7,30)$ | $(0,17,7,30)$ | $(0,17,1,10)$ |

In each of these six tests the first three incidence lines agree as complete Boolean vectors and the fourth lines differ. Every possible distinguished axis and both ordinary-axis orders are therefore excluded in both cubes. The proof allows arbitrary independent labelings in the three slots.

## Scope and priority

The authors had already constructed both group and non-group cubes at order 16. They also identified the Singer construction as the only order-15 *group* cube up to equivalence. The contribution here proves the non-group property of two explicit arrays outside the published 16-point parameters. The finite examples establish the requested comparisons with 16. Unboundedness and least possible order are separate, stronger questions. Neither follows from two examples. A repository search through 28 November 2026 found no earlier determination of these two specific non-group cases in the authors' references, data tables, later projection-cube literature, or under semifield, incidence-tensor and transposable-design terminology. [Authors' data and group-cube counts](https://web.math.pmf.unizg.hr/~krcko/results/cubes.html) · [Krčadinac and Pavčević on higher-dimensional designs](https://arxiv.org/abs/2412.09067)

## Reproducibility

Run `python check.py` in the standalone result directory. This uses only the standard library, checks all 138 planes and tests every displayed pair of rectangles on its full lines. For the 15-point cube it additionally checks the failure of associativity on three normalized Latin tables.

In a Lean 4.36.0 project with the matching Mathlib, run `lake env lean -M 5700 -j1 -DwarningAsError=true Proof.lean`. For each concrete cube, `design_axioms` proves the cardinalities of the marked-point sets in every plane and of their pairwise intersections. The theorem `not_a_group_cube` excludes every group, reindexing and axis order permitted in the construction. Both theorem pairs report exactly `propext`, `Classical.choice` and `Quot.sound`.
