STATUS: PROVED

# The 2,158 cocyclic Hadamard classes of order 68

Exactly **2,158** ordinary Hadamard equivalence classes of order 68 contain a cocyclic matrix. Of these, **1,426** contain a transposed Ito matrix, including all five circulant Williamson-type classes. The other **732** contain the third array of Barrera Acevedo, Dietrich and Ó Catháin. Every one of these 732 classes answers their Conjecture 5.1(b) at the prime 17. The existence question at all primes congruent to 1 modulo 4 remains open here. [Original question and Table 1](https://users.monash.edu/~heikod/files/CHM4p.pdf#page=13)

An ordinary equivalence permutes and negates rows and columns independently. Rows and columns keep their separate roles. Transposing every member of one family gives a bijection onto the classes of the transposed family.

The third array has an equivalent description in terms of binary periodic Golay pairs. In the cyclic group ring on $C_{17} \times C_2$, write $u$ for the generator of $C_2$ and set $A=W+uZ$ and $B=X-uY$. Expanding $AA^*+BB^*=68$ gives the two third-array Gram equations below. Crnković, Dumičić Danilović, Egan and Švob classified the length-34 pairs into 373 equivalence classes in 2022. Lumsden, Kotsireas and Bright independently confirmed that count. The 732 here count the resulting matrices under signed row and column equivalence. The full order-68 count also includes 1,426 transposed-Ito classes. [Length-34 classification](https://doi.org/10.1007/s10801-021-01084-0) · [Independent enumeration, Table 3](https://arxiv.org/abs/2408.15611)

**Verification.** The full classification has a written proof and an exact executable census, not lean checked yet. The input is generated from the five block forms in the authors' Theorem 4.5(a). The checker compares full signed graphs and can write a representative of every class. Lean verifies that the displayed four-mask example has entries ±1 and Gram matrix 68 times the identity. [Exact checker](check.py) · [Lean proof for the example](Proof.lean)

## Reproduce the census

The checker uses Python 3.10 or later, NumPy for integer arithmetic and python-igraph for the BLISS canonical graph labeling and automorphism count. The tested versions were Python 3.12.10, NumPy 2.5.5 and igraph 0.11.9. From the folder containing the checker, run

    python -m pip install numpy igraph
    python -I -B check.py

The expected output is

    1,500 normalized third-array tuples and 2,688 normalized Ito tuples
    732 third-array classes, each with signed automorphism group of order 136
    1,426 transposed-Ito classes, disjoint from all 732 third-array classes
    all five circulant Williamson-type classes occur among the transposed-Ito classes
    2,158 cocyclic Hadamard equivalence classes of order 68

To save one representative per class, use

    python -I -B check.py --representatives representatives.txt

Each line of that file gives the template and four decimal integers in the order W, X, Y, Z. A set bit denotes a minus sign and the least significant bit is position zero. For a transposed-Ito representative, first construct the specified Ito matrix and then transpose it. For example, a representative of the third type has masks 1703, 699, 100656, 35169. Its four row sums are 3, 3, 5, 5.

## Which templates suffice

Santiago Barrera Acevedo, Heiko Dietrich and Pádraig Ó Catháin classified the cocyclic matrices of order 4p for primes through 13 and described the unfinished computation at 17. Their Theorem 4.5(a) gives five possible templates at 17. Proposition 4.4(b) identifies the first two, up to ordinary equivalence, as circulant Williamson type and **transposed** Ito. The remaining three arise from the authors' §5 arrays with block signs indexed by the binary dot product. Two are ruled out below. [Theorem 4.5 and Proposition 4.4](https://arxiv.org/pdf/1904.11460v2#page=6) · [Journal article](https://doi.org/10.1002/jcd.21664)

Write the four block labels as the binary vectors 0, 1, 2, 3 with addition by xor. The word in block (r,c) is indexed by r xor c. Each block uses the entry at j−i in that word, or i−j when the block is transposed. The Williamson and Ito block sign rows in order are `++++`, `+-+-`, `+--+`, `++--`. All four Williamson block rows use j−i. Ito uses i−j in rows 2 and 3 and j−i in rows 0 and 1. The third type uses the sign rows `++++`, `+-+-`, `++--`, `+--+` and reverses precisely rows 1 and 2. All internal coordinates are read modulo 17. [Source arrays](https://arxiv.org/pdf/1904.11460v2#page=2)

### Two empty families

Work in the cyclic group ring. A word is its sign polynomial and a star inverts the cyclic variable and conjugates scalar coefficients. Integers on the right of group-ring equations multiply the identity element. Lowercase letters denote the sums of the four words.

In the first excluded array, with all four block rows untransposed, apply the array to a vector with block multipliers (1,i,i,−1). The new multipliers are (1,−i,−i,−1), and the common operator is W−Z+i(X+Y). Orthogonality makes its half f satisfy ff* = 17. Every coefficient of f is a Gaussian integer of norm at most two. Its augmentation α has norm 17, so α and its conjugate generate distinct Gaussian primes above 17. Modulo α the ring is the truncated polynomial ring over the field of 17 elements with (t−1)¹⁷ = 0. The augmentation of f* is nonzero, hence f* is a unit and f reduces to zero. A nonzero multiple of α has norm at least 17, a contradiction. This case is also covered by the earlier nonexistence results of Bailera, Borges and Rifà, and by Turyn's circulant complex Hadamard obstruction. [Bailera–Borges–Rifà, Propositions 3.7 and 3.21](https://arxiv.org/pdf/1808.08747) · [Turyn's result as stated in Arasu, Theorem 4.6](https://arhiva.math.uniri.hr/NATO-ASI/abstracts/arasu.pdf#page=19)

In the second excluded array the bottom two block rows are transposed. The upper-right block of its Gram matrix gives WZ = XY. Write P = WW*, Q = XX*, R = YY*, S = ZZ*. Then PS = QR and P+Q+R+S = 68, so (P+Q)(P+R) = 68P. On augmentation, (w²+x²)(w²+y²) = 68w². The odd w has 0 < w² ≤ 68, so exactly one factor vanishes modulo 17. The other factor is a unit in the same truncated ring. Thus every coefficient of one of P+Q and P+R is a multiple of 17. Its shift-one coefficient is a sum of two periodic binary autocorrelations. Each is 17 modulo 4 because the number of sign changes on a cycle is even. Their sum lies between −34 and 34 and is 2 modulo 4. The only possibilities divisible by 17 are −34 and 34. The odd cycle cannot alternate at every edge. The positive extreme makes W constant, contradicting w² ≤ 68.

## Exhausting the word choices

For the Ito array the nontrivial off-diagonal equation is the vanishing of the antisymmetric part of WX* + YZ*. For the third array it is equality of the symmetric parts of WZ* and XY*. In full, the conditions are

    WW* + XX* + YY* + ZZ* = 68                         (both)
    WX* − XW* + YZ* − ZY* = 0                          (Ito)
    WZ* + ZW* = XY* + YX*                              (third).

These follow by multiplying block rows of matching transpose status. Products between block rows of opposite status cancel in pairs by commutativity. Thus the equations suffice for every row pair. The checker also forms each surviving matrix and computes the Hamming distance of all 2,278 pairs of distinct rows.

The augmented diagonal equation has only two multisets of positive odd magnitudes, (1,3,3,7) and (3,3,5,5). In the third array wz = xy, so both matched pairs WZ and XY have magnitudes 3 and 5 and the four row sums have positive sign product. In the Ito array both sign products occur. The following signed row and column operations justify the reductions.

- Multiplying the four words by a sign function that is a constant times a binary character of their labels factors into changes of row and column signs. These eight functions give all even-negative sign patterns. Thus one may arrange all sums positive when the sign product is positive, and only W negative otherwise.
- Each permutation σ preserving the matching of the two pairs as an unordered partition lifts to a block-equivalence after a choice of word signs. Write σ(k) = Lk + t on the binary labels. Map rows by L and columns by σ, so the new word label is σ(r+c). For a trial word-sign function e, the requisite sign at (r,c) is the product of e(r+c), the old block sign, and the new block sign. It factors into a row sign and a column sign exactly when each entry times entry (0,0) equals the product of the entries at (r,0) and (0,c). The checker tests all sixteen positions, all eight label permutations and all sixteen word-sign functions. L preserves the transpose status. For Ito the resulting four magnitude layouts in WXYZ order are (3,3,7,1), (7,3,3,1), (3,3,5,5), (3,5,3,5). The third type needs only (3,3,5,5).
- The two matched pairs may be rotated independently by u and v. Give the two internal row groups shifts 0 and u+v, and the two column groups shifts u and v, grouping block labels by transpose status. This changes the signed internal argument by u for the first matched pair and v for the other. Common multiplication of all internal coordinates by any nonzero residue is another equivalence. Thus one may take W minimal under all affine position maps and the leading word of the other pair minimal under cyclic shifts. Every other word ranges over all subsets of the specified size. If W is to have negative sum, choose its positive-sum orientation first and negate it on output.

The arithmetic uses 8 as a primitive 17th root in the field of 103 elements. At a nontrivial root the sign word whose negative set is A evaluates to −2 times the indicator polynomial of A. After division by four the two pair norms therefore sum to 17. The pair cross terms must agree in the third type, or sum to zero in Ito after the row-sum signs are restored. Compute all eight inverse frequency pairs. A lookup on four pairs finds candidates, and all eight pairs are compared exactly. The prescribed row sums supply the remaining trivial frequency. Since the 17 distinct roots determine the residue polynomial and the signed Gram deviations have integer coefficients of absolute value at most 68, these modular equalities are equivalent to the integer ones. This gives 1,500 normalized third-array tuples. Ito gives 251, 343, 372 and 378 for each of the two sign products in the displayed layout order, or 2,688 tuples.

## Ordinary equivalence, cocyclicity and the total

A matrix defines a bipartite graph with a vertex for each sign of each row and of each column. Join a signed row to a signed column when the product of their signs equals the matrix entry. Give rows and columns different colors. On either side the unique vertex with neighborhood disjoint from a given vertex is its opposite. Every other pair on that side has 34 common neighbors by Hadamard orthogonality. Consequently color-preserving graph isomorphisms give precisely the desired signed equivalences. The checker canonicalizes each full graph and compares every adjacency bit and the vertex colors. It returns **732** distinct third-array classes and **1,426** distinct transposed-Ito classes. Their two sets of full canonical forms are disjoint.

For circulant Williamson type the four words are pairwise amicable, meaning UV* = VU* for every pair. This condition is part of the Williamson-type construction and is necessary even in the larger quaternion-type construction with circulant blocks. Hence those words satisfy the Ito equations as well. In the enumeration, the word signs accompanying block permutations, common decimation and a common cyclic shift preserve Williamson-type equivalence. To undo the independent shift of the two pairs, test all 17 relative rotations of Y,Z against W,X. Testing all six amicability conditions gives 26 aligned tuples and exactly five ordinary Williamson-type classes. Comparing their full canonical forms places all five among the 1,426 transposed-Ito classes. Bennett, Bright, Colinot and Nayak independently reported the five ordinary classes at length 17 in their Williamson-type census. [Bennett–Bright–Colinot–Nayak, Table 1 and appendix](https://arxiv.org/abs/2601.22337)

For completeness, each surviving matrix is cocyclic. Let S be its block sign table. For h = 1,2 translate both block labels by h under xor, with row correction aₕ(r) = S(r+h,h) and column correction bₕ(c) = S(h,c+h)S(h,h). Reflect both internal coordinates precisely when this translation changes the row transpose status. The two signed translations square to the common central sign change κ. In the Ito and Williamson sign table they anticommute, giving a quaternion group of order eight. In the third sign table they commute, giving a group of order eight isomorphic to C₄ × C₂. The checker verifies the sign relations entry by entry. Adjoining the simultaneous internal translation of order 17 gives a group of order 136, because every block generator either preserves or inverts this translation. It acts transitively, hence regularly, on both the 136 signed rows and the 136 signed columns. This is the signed regular-subgroup characterization of cocyclicity. Transposition exchanges the two actions. [Flannery, cocyclicity and Hadamard groups](https://doi.org/10.1006/jabr.1996.6949)

The full signed automorphism count for each of the 732 third-array classes is 136. Its order-eight abelian subgroup is therefore a Sylow 2-subgroup, which rules out a quaternion subgroup. In every Williamson-type matrix, even with general square blocks, the same quaternion generators work with no internal reflection. A transposed Ito matrix inherits the quaternion group by interchanging its row and column actions. Thus each third-array class satisfies the inequivalence required by Conjecture 5.1(b). The two surviving disjoint families account for **732 + 1,426 = 2,158** cocyclic classes.
