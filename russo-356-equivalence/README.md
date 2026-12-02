STATUS: PROVED

# Eleven sequence classes give exactly 44 skew Hadamard matrix classes

Reading the second sequence of a single construction backwards can change which matrix it represents. Across the eleven length-89 quadruples on the *Hunting Hadamards* board, the allowed sequence operations give exactly four distinct matrix classes per quadruple. Together the 44 matrices produce **15,664 pairwise nonisomorphic tournaments on 355 players**. Every player beats 177 opponents and every two players beat exactly 88 of the same opponents. Each tournament has only the identity automorphism.

The November 2026 construction and the original eleven quadruples are the work of the vxvware search on the project maintained by Vincent Russo and Trevor Vincent. We determine what all equivalent presentations of those quadruples give under ordinary signed row and column permutations. The count is specific to those eleven sequence classes. [Construction record](https://hadamards.com/cells/n89-skew-sds.html) · [Original quadruples in board order](https://hadamards.com/cells/n89-skew-sds.txt) · [Published first matrix](https://hadamards.com/matrices/skew-356.txt)

## How one sequence class gives four different matrices

The first deposited quadruple gives a skew Hadamard matrix with 217,102,731 four-row subsets of magnitude four. Read its second sequence backwards, fixing position zero, and the count becomes 217,100,829. Reversing a sequence is allowed in the board's definition of equivalent inputs. The change in this matrix invariant proves that the two outputs are inequivalent.

For each of the eleven deposited quadruples, **exactly four ordinary Hadamard equivalence classes** arise from all skew Goethals–Seidel arrays built using equivalent input sequences. All 44 classes differ. Representatives are the original matrix, its transpose, the matrix with its second sequence reversed, and the transpose of that matrix. Combining these representatives with all choices of a distinguished index gives 15,664 pairwise nonisomorphic rigid doubly regular tournaments. The published order-356 construction and its eleven initial sequence classes are due to the Hunting Hadamards project. This count concerns the matrices obtainable within those sequence classes. [Deposited inputs](https://hadamards.com/cells/n89-skew-sds.html) · [Sequence conventions](https://github.com/vxvware/goethals-seidel-challenge/blob/27a9cda7cb9ed77b4e34e6dca40f551547d6610a/verify/equivalence.py)

### An upper bound from six blocks

Write the four sequences as $`A,B,C,D`$, with $`A`$ in the skew slot. Only that sequence can have skew type, since the other three have absolute row sum greater than one. The verifier checks this for every input. Only one cyclic center gives a skew $`A`$ with diagonal sign positive. Multiplication of all indices by a unit is a common reindexing. Independent reversal of $`A`$ can be absorbed into the common multiplier $`-1`$, leaving possible reversals of the other three sequences. These reductions also handle a change of the order in which the four source sequences were listed.

To see the reindexings explicitly, write $`x=i+1/2`$, $`y=j+1/2`$ for the internal indices modulo 89. The diagonal blocks read $`A(y-x)`$. Above the diagonal the six blocks in positions 01, 02, 03, 12, 13, 23 are as follows. The argument of each of the first three entries is $`-(x+y)`$ and the argument of each of the last three is $`x+y`$.

~~~text
 B   C   D   -D   C   -B
~~~

The blocks below the diagonal are determined by skewness. Scaling every internal index by the same unit scales the arguments of all four sequences by that unit. The broader convention allowing an independent cyclic shift of each sequence produces the same matrix classes. If the arguments of $`B,C,D`$ are shifted by $`h_1,h_2,h_3`$, translate the four positions by $`t_0,t_1,t_2,t_3`$ in both coordinates. Set $`2t_0=-(h_1+h_2+h_3)`$ and $`t_k=-h_k-t_0`$ for $`k=1,2,3`$. Then the four translations sum to zero. The edges incident to block 0 pick up $`-(t_0+t_k)=h_k`$. Each opposite edge picks up the same $`h_k`$. The diagonal arguments are unchanged. The unique skew center already handles shifts of $`A`$.

There are now $`6\cdot8\cdot8=384`$ settings for the ordering, signs and directions of $`B,C,D`$. Encode each upper block by its sequence name, coefficient sign and argument direction. Permuting the four block positions permutes the edges. If the new upper edge came from below the diagonal, its coefficient changes sign. Simultaneously negating block row and column $`i`$ changes both copies of each incident edge's sign. Of the sixteen possible choices of four signs, simultaneous negation makes complementary choices identical on every edge.

The verifier enumerates all 24 block permutations and eight effective choices of signs. The four representatives cover four disjoint sets of 96 templates, exhausting the 384 settings. To encode a transpose, reindex each internal coordinate by its negative. This restores the diagonal $`A(y-x)`$ and toggles all three coefficient signs and all three argument directions. The symbolic comparisons apply to every entry in every block. They give actual signed permutation equivalences, independently of the particular sign strings. [Template verifier](check.py)

### Proving the four classes really differ

For every representative count all four-row sets $`U`$ with $`c_H(U)=4`$, where $`c_H(U)`$ is the absolute sum of their columnwise sign products. All 44 counts are distinct. Their invariance under arbitrary signed row and column permutations is proved below. The four numbers per input appear in the verifier output in the representative order given above. The earlier threshold of 108 distinguishes the original eleven matrices and their transposes, but some of the new representatives tie at that threshold.

For all 44 matrices, every row is uniquely determined within its matrix by its three rooted counts at magnitudes 36, 60 and 20. The same holds for columns since the representatives include transposes. Thus each matrix has precisely the two global signed automorphisms described below. Marking one of its 356 indices distinguishes $`44\cdot356=15664`$ tournaments, in 7,832 converse pairs. In each, every player beats 177 opponents and each two players beat 88 common opponents. The original eleven matrices and their transposes account for half this collection.

## The original matrices and their transposes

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

For each row $`i`$ record two integers. The first counts four-sets containing $`i`$ for which $`c_H(U)=36`$. The second counts the corresponding sets with $`c_H(U)=60`$. Every signed equivalence carries this ordered pair to the pair at the image row. In each of the 22 orientations, all 356 rows have distinct pairs. Applying the same argument to the transpose fixes the columns. For the larger set of 44 representatives the verifier adds a third rooted bin, magnitude 20. All 356 triples are distinct within each orientation. The same invariance argument applies coordinate by coordinate.

Consequently, every signed automorphism fixes every row index and every column index. Its remaining signs satisfy $`r_i s_j H_{ij}=H_{ij}`$ for every entry. Since every entry is nonzero, all row and column signs equal one common sign. Both global choices act trivially on the entries. The full stabilizer, represented as pairs of signed permutation matrices, has exactly two elements.

## Choosing the tournament

Let $`H`$ be one of the 22 orientations. Write $`S=H-I`$. Skewness and orthogonality give $`S^T=-S`$ and $`SS^T=355I`$. Choose an index $`p`$, and take a diagonal sign matrix $`D`$ with $`D_{pp}=1`$ and $`D_{jj}=S_{pj}`$ for $`j\ne p`$. Move $`p`$ to the first position in both coordinates. The normalized matrix has the following block form.

```math
DSD=\begin{pmatrix}0&\mathbf1^T\\-\mathbf1&T\end{pmatrix}.
```

The bottom block $`T`$ is skew, has zero diagonal and has signs off the diagonal. Declare that $`i`$ beats $`j`$ when $`T_{ij}=1`$. From the off-diagonal and lower diagonal blocks of the normalized product with its transpose we get $`T\mathbf1=0`$ and $`TT^T=355I-J`$, where $`J`$ is the all-ones matrix of size 355. The adjacency matrix is $`A=(J-I+T)/2`$. Every row has sum 177. Since $`TJ=JT=0`$, expansion gives $`AA^T=89I+88J`$. Its off-diagonal entries count common opponents beaten by each pair. This is the classical construction of a doubly regular tournament. [K. B. Reid and Ezra Brown, *Doubly regular tournaments are equivalent to skew Hadamard matrices*](https://doi.org/10.1016/0097-3165(72)90098-2)

An isomorphism of two of these tournaments preserves their signed cores. Extend it by sending the distinguished border index of the first matrix to that of the second. The bordering signs are fixed, so this simultaneous row and column permutation carries one full normalized matrix to the other. Undo the diagonal signs and the index reorderings, then add the identity. The result is a signed equivalence of the parent Hadamard matrices sending the first distinguished index to the second. Distinct parents are inequivalent. Within one parent every signed automorphism fixes every index, forcing the distinguished indices to coincide and the tournament isomorphism to be the identity.

The eleven deposited presentations and their transposes therefore yield $`22\cdot356=7832`$ pairwise nonisomorphic rigid tournaments. Across all 44 representatives the count is $`44\cdot356=15664`$. Transposing the parent negates $`S`$. For the same distinguished index, each remaining diagonal normalizing sign also changes sign, so the core changes from $`T`$ to $`-T`$. Thus the original set forms 3,916 converse pairs and the expanded set forms 7,832.

## Verification

Run `python check.py` in this folder. The verifier works offline and checks SHA-256 digests against the published sign sequences and first matrix. It verifies skewness and orthogonality, counts every unordered four-row set in each orientation and tests the tournament parameters at one distinguished index per orientation. NumPy and Numba accelerate the calculation if installed. The command `python check.py --python` uses only the Python standard library. Run `lake build` at the public repository root to build the formal arguments.

Exact check, **not lean checked yet** for the full computational result. Lean checks the 384 symbolic templates against explicit signed block relabelings, the four-row invariance and rooted-count arguments, the extension of tournament isomorphisms to signed equivalence, and distinctness of the 44 stated integers. Independent CPU and GPU enumerations establish the finite counts on the actual sign matrices. [Verifier](check.py) · [Formal arguments](Proof.lean)
