STATUS: PROVED

# Exactly 22 column erasures can make the order-44 Paley matrix ambiguous

Erase any 21 columns of the order-44 Type I Paley Hadamard matrix. The remaining columns determine all the missing columns, up to signs and order. At width 22, precisely **1,892 of the 2,104,098,963,720 deletions** allow two restorations. Every other deletion has one. Each exception comes from exchanging two rows, possibly negating both of them as well.

This answers the unnumbered fixed-label question in Section 5 of Muhammad Nadir Shah Khan’s December 2, 2026 preprint. Khan had proved uniqueness through width 13 and given the width-22 row exchange. Our exhaustive check proves its optimality and classifies every exception at the threshold. [Khan, version 1, Section 5](https://paley-hadamard-erasures.nadirkhan990.chatgpt.site/v1/manuscript.pdf#page=5)

The matrix entries are signs and its columns are mutually orthogonal. In a fixed-label restoration every surviving entry and every row label stays fixed. Two choices of missing columns are identified under permutations and independent sign changes within the missing block. Ordinary Hadamard equivalence also permits signed row permutations. Our classification shows that reaching another ordinary equivalence class requires **at least 23** erased columns. Its first possible width above 22 is undetermined here.

The full result has the status **exact check, not lean checked yet**. The executable verifies the matrix, its symmetries, the complete finite search and every row-exchange witness. Lean verifies the cubic-moment covering argument and the two finite-set implications transferring the search bounds to uniqueness or exactly two bases. [Executable verifier](check.py) · [Lean proof](Proof.lean)

## Which columns could a restoration use?

Let $`h_j`$ be the original columns. A **sign line** identifies a sign vector $`y`$ with its negative. Choose the unique representative with first sign positive. Define its support in the original orthogonal basis by

```math
S(y)=\{j:h_j^T y\ne0\}.
```

For a deletion $`D`$, a sign line is orthogonal to all survivors exactly when $`S(y)\subseteq D`$. A support of size one gives one of the original column lines, since the columns are an orthogonal basis. We call all other candidate lines *extra*. If a completed basis uses an extra line $`y`$, every original line indexed by $`S(y)`$ is excluded from that basis.

If a restored basis uses an extra line of support at least 18, it omits at least 18 original lines, so its 44 lines must include at least 18 extra lines. This gives a quick test for uniqueness whenever fewer than 18 extra lines are available.

## Why thirty cases cover every 22-column deletion

Use label 0 for infinity and label $`1+a`$ for $`a\in\mathbb F_{43}`$. Take the diagonal and first row to be positive, the first column below its diagonal to be negative, and the other off-diagonal entry in row $`1+a`$, column $`1+b`$ to be the quadratic character of $`a-b`$. This is Khan’s determinant convention. Translation by one and inversion $`x\mapsto-1/x`$ induce permutations of the labels. Each acts on the matrix by the corresponding simultaneous permutation of rows and columns, up to row and column signs. To check this directly, form $`R_{ij}=H_{g(i),g(j)}H_{ij}`$ for either permutation. The verifier checks $`R_{ij}R_{00}=R_{i0}R_{0j}`$ for every pair. Such a transformation preserves the sign lines, permutes their supports, and transports restorations bijectively.

The map $`x\mapsto-1/(x+4)`$, a composition of those generators, cyclically permutes the following eleven labels in the displayed order.

```text
0  1  33  38  23  39  2  18  3  8  40
```

Call their set $`B`$. Closing it under the two generators gives 3,612 distinct eleven-element blocks. Checking all singletons, unordered pairs and unordered triples shows that each occurs in respectively 903, 210 and 45 blocks. Implicit in the closure check is that every block is an image of $`B`$ by an actual signed symmetry.

For any fixed 22-set $`D`$, let $`X`$ be its intersection size with a uniformly chosen block. Counting incidences gives $`\mathbb{E}\binom{X}{j}=\binom{22}{j}\lambda_j/3612`$ for $`j=1,2,3`$, where the three incidence numbers are as above. Substitution gives

```math
\mathbb E[(X-5)(X-9)(X-10)]=-342/43.
```

The polynomial on the left is nonnegative at every integer $`X\ge5`$. Indeed, the last two factors have consecutive integer roots. Thus some block meets $`D`$ in at most four labels. Apply an inverse symmetry to bring that block to $`B`$, and enlarge its intersection to any four positions in $`B`$. The other seven columns in $`B`$ survive. Rotating those four positions by the eleven-cycle preserves the problem. There are $`\binom{11}{4}/11=30`$ orbits since a four-set has trivial rotational stabilizer.

## The exhaustive integer check

For each of these thirty seven-column templates, split the 44 row signs into two halves of 22. Enumerate the $`2^{21}`$ left masks with first sign positive and all $`2^{22}`$ right masks. For each half, compute its seven Hamming distances to the corresponding halves of the fixed columns. A pair of masks is orthogonal to all seven columns exactly when the two distances in every coordinate sum to 22. Each distance fits in five bits. The program joins the two lists on all thirty-five bits of the exact distance key.

Each match is one normalized sign line, and each normalized sign line orthogonal to the template occurs once. Compute its support by testing Hamming distance to the remaining 37 original columns. Discard the line once its support exceeds 22, and exclude the original eligible lines. For each remaining support, generate every 22-set of eligible indices containing it. Each line contributes once to each such deletion. Sorting the resulting masks and measuring equal runs counts all extra lines per deletion, including distinct lines with identical support. To limit memory the checker groups masks by their first six eligible-index bits.

Every extra line encountered has support at least 18. For each template the program extracts every deletion with at least 18 available extra lines. It compares the resulting list against the eligible agreement and disagreement halves of row pairs. The lists coincide, and each listed deletion has exactly 22 extra lines. These deletions occur 235 times across the thirty templates, where a deletion can occur in several templates. The family of row-pair agreement and disagreement halves is preserved by signed matrix symmetries. Indeed column signs cancel in a row comparison, and row signs may interchange agreement with disagreement. The covering argument therefore applies this list comparison to every 22-set.

## The 1,892 exceptions and their two restorations

Two rows disagree in exactly 22 positions. Erase the columns in those positions and interchange the rows. All retained columns are unchanged. For the complementary deletion, interchange the rows and negate both. In either case each changed column has exactly two signs flipped. The switched lines form a valid restoration by orthogonality. Flipping two signs gives distance two from the original line, and all other original lines have distance 22 under either sign. This supplies 22 distinct extra lines, exhausting the search count. The checker directly verifies that all $`2\binom{44}{2}=1892`$ row-pair halves are distinct.

Each switched line from the missing block has nonzero inner product with **every** original line in that block. For the same column the product is 40. For two different columns orthogonality held before the switch, and the two flipped positions contribute with the same sign to the change, giving $`+4`$ or $`-4`$. Thus a restored basis cannot mix the two sets of 22 lines. Each exceptional deletion has exactly the original and switched restorations. For all other 22-sets the support bound above gives uniqueness. Both exceptional restorations belong to the same ordinary Hadamard equivalence class.

Finally, two restorations at a smaller width would remain distinct on enlarging the deletion to width 22 by appending the same newly erased original lines to both. They would share at least one restored line. The two alternatives at every exceptional width-22 deletion have disjoint sets of restored lines, ruling this out.

## Replay

Run `python check.py` or `python -I -B -O check.py` in this folder. The checker uses the Python standard library and compiles the included search code in a fresh temporary directory. It requires Python 3.10 or later and a C++17 compiler. GCC or Clang on a 64-bit system, or the x64 MSVC build tools on Windows, suffice. No matrix data, downloaded packages, or GPU are needed. Run `lake build` at the repository root for the Lean statements. [Proof.lean](Proof.lean)
