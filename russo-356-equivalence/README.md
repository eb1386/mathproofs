STATUS: PROVED

# 7,832 different tournaments on 355 players

In each tournament, every player beats 177 opponents, and every two players beat exactly 88 of the same opponents. The 7,832 tournaments are pairwise nonisomorphic. Even within one of them, the identity is the only relabeling that preserves all outcomes.

The starting data are the eleven skew Hadamard matrices of order 356 on the *Hunting Hadamards* board. The project credits the vxvware search and is maintained by Vincent Russo and Trevor Vincent. The board lists its November 2026 constructions by their Goethals–Seidel quadruples. Here we compare the resulting matrices under arbitrary signed row and column permutations, then use them to distinguish tournaments. The count is specific to this collection. [Construction record](https://hadamards.com/cells/n89-skew-sds.html) · [Eleven quadruples in board order](https://hadamards.com/cells/n89-skew-sds.txt) · [First matrix](https://hadamards.com/matrices/skew-356.txt)

## Distinguishing the matrices

Write $`H_1,\ldots,H_{11}`$ for the published matrices in board order. Consider each matrix and its transpose. Two matrices are ordinarily Hadamard equivalent if one can permute and negate rows and, independently, permute and negate columns to obtain the other.

For a set $`U`$ of four distinct rows, let

```math
c_H(U)=\left|\sum_j\prod_{i\in U}H_{ij}\right|.
```

A column sign occurs four times in its summand. Row signs contribute a single overall sign, removed by the absolute value. A row permutation relabels the four-set, and a column permutation reorders the summands. Thus the number of four-sets in any specified range of values is an invariant. Cooper, Milas and Wallis introduced the four-row profile in 1978. [W. D. Wallis, *On the zeroes of profiles*](https://doi.org/10.1017/S1446788700033140)

Count four-sets for which $`c_H(U)\ge108`$. This asks whether at least 232 of the 356 columns give the same product sign. The verifier visits all $`\binom{356}{4}=658029065`$ unordered four-sets once for each orientation. Each ordered pair below gives the count for a matrix followed by the count for its transpose, in the original board order.

~~~text
(186,188) (187,192) (280,284) (154,153) (220,217) (230,226)
(210,207) (237,228) (121,130) (167,156) (196,200)
~~~

All 22 counts are different. This proves pairwise inequivalence under ordinary Hadamard equivalence. If transposition is also allowed, the collection has exactly eleven classes.

## Fixing every index

For each row $`i`$ record two integers. The first counts four-sets containing $`i`$ for which $`c_H(U)=36`$. The second counts the corresponding sets with $`c_H(U)=60`$. Every signed equivalence carries this ordered pair to the pair at the image row. In each of the 22 orientations, all 356 rows have distinct pairs. Applying the same argument to the transpose fixes the columns.

Consequently, every signed automorphism fixes every row index and every column index. Its remaining signs satisfy $`r_i s_j H_{ij}=H_{ij}`$ for every entry. Since every entry is nonzero, all row and column signs equal one common sign. Both global choices act trivially on the entries. The full stabilizer, represented as pairs of signed permutation matrices, has exactly two elements.

## Choosing the tournament

Let $`H`$ be one of the 22 orientations. Write $`S=H-I`$. Skewness and orthogonality give $`S^T=-S`$ and $`SS^T=355I`$. Choose an index $`p`$, and take a diagonal sign matrix $`D`$ with $`D_{pp}=1`$ and $`D_{jj}=S_{pj}`$ for $`j\ne p`$. Move $`p`$ to the first position in both coordinates. The normalized matrix has the following block form.

```math
DSD=\begin{pmatrix}0&\mathbf1^T\\-\mathbf1&T\end{pmatrix}.
```

The bottom block $`T`$ is skew, has zero diagonal and has signs off the diagonal. Declare that $`i`$ beats $`j`$ when $`T_{ij}=1`$. From the off-diagonal and lower diagonal blocks of the normalized product with its transpose we get $`T\mathbf1=0`$ and $`TT^T=355I-J`$, where $`J`$ is the all-ones matrix of size 355. The adjacency matrix is $`A=(J-I+T)/2`$. Every row has sum 177. Since $`TJ=JT=0`$, expansion gives $`AA^T=89I+88J`$. Its off-diagonal entries count common opponents beaten by each pair. This is the classical construction of a doubly regular tournament. [K. B. Reid and Ezra Brown, *Doubly regular tournaments are equivalent to skew Hadamard matrices*](https://doi.org/10.1016/0097-3165(72)90098-2)

An isomorphism of two of these tournaments preserves their signed cores. Extend it by sending the distinguished border index of the first matrix to that of the second. The bordering signs are fixed, so this simultaneous row and column permutation carries one full normalized matrix to the other. Undo the diagonal signs and the index reorderings, then add the identity. The result is a signed equivalence of the parent Hadamard matrices sending the first distinguished index to the second. Distinct parents are inequivalent. Within one parent every signed automorphism fixes every index, forcing the distinguished indices to coincide and the tournament isomorphism to be the identity.

There are therefore $`22\cdot356=7832`$ pairwise nonisomorphic rigid tournaments in this construction. Transposing the parent negates $`S`$. For the same distinguished index, each remaining diagonal normalizing sign also changes sign, so the core changes from $`T`$ to $`-T`$. Thus the collection forms 3,916 pairs under reversal of every game.

## Verification

Run `python check.py` in this folder. The verifier works offline and checks SHA-256 digests against the published sign sequences and first matrix. It verifies skewness and orthogonality, counts every unordered four-row set in each orientation and tests the tournament parameters at one distinguished index per orientation. NumPy and Numba accelerate the calculation if installed. The command `python check.py --python` uses only the Python standard library. Run `lake build` at the public repository root to build the formal arguments.

Exact check, **not lean checked yet** for the full computational result. Lean proves that the four-row counts are invariant, that the two rooted counts can force rigidity and that the 22 displayed counts are distinct. Independent CPU and GPU calculations agree on the full profiles and on every rooted signature used below. The matrix enumerations and the tournament deduction are verified outside Lean. [Verifier](check.py) · [Formal arguments](Proof.lean)
