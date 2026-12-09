STATUS: PROVED

# Five eight-level factors fit on 32 runs

Label the levels of a factor $0,\ldots,7$, with consecutive levels grouped into the four pairs $\{0,1\},\{2,3\},\{4,5\},\{6,7\}$. For any two distinct factors $i,j$, record the full level of $i$ and the pair containing the level of $j$. Require each of the 32 possibilities to occur in exactly one row, in both orders. The maximum number of factors is **five**.

There is a sharper result when some factors stay at four levels. Start with $m$ four-level factors on 32 runs such that every pair of columns visits each of its 16 cells twice. A column is *refinable* if every level can be split in two so that its eight full levels form a bijective grid with each other coarse column. Different refined columns may use different splits. For $m=2,3,4,5,6,7,8,9$, the maximum number that can be refined simultaneously is **2, 3, 4, 5, 4, 4, 1, 1**, respectively. Ten coarse columns are impossible.

Ye Tian and Hongquan Xu give the full-factor condition as $\mathrm{SOA}_{\alpha}(n,m,q,2+)$ in §7 of *A stratified L₂-discrepancy with application to space-filling designs*, here with $(n,q,\alpha)=(32,8,2)$. It generalizes the strength-two-plus framework of Yuanzhen He, Ching-Shui Cheng and Boxin Tang. The claim here is an extremal result for these parameters. The mixed array giving the width-nine example is already listed by A. S. Hedayat, N. J. A. Sloane and John Stufken as Example 9.19. [Tian and Xu, §7](https://doi.org/10.1093/jrsssb/qkaf055) · [He, Cheng and Tang](https://doi.org/10.1214/17-AOS1555) · [Hedayat, Sloane and Stufken’s array directory](https://neilsloane.com/oadir/index.html)

## The five-factor construction

He and Tang's Lemma 4 implies the five-column upper bound when the coarse array contains a repeated row. They also describe the doubled affine plane that underlies the construction below. The unrestricted upper bound includes coarse arrays whose rows are all distinct. [He and Tang, Lemma 4 and the example following it](https://arxiv.org/abs/1407.0204)

Take the 32 rows $(x,y,t)$ in $\mathbb F_4^2\times\{0,1\}$. Use $x$ and the four functions $y+sx$, $s\in\mathbb F_4$, as coarse columns. The fine bit for each column is $t$. Prescribing coarse values in any two distinct columns determines $(x,y)$ uniquely, and the full value of the first column determines $t$. Deleting factors gives the lower bounds through width five.

## Exhausting all candidates with two refinements

J. P. Morgan and Nizam Uddin previously determined the maximum of five additional coarse columns when the two anchors split by the same layer bit. They give a seven-column example in Table 3. Testing all possible splits in that particular table gives exactly two refinable columns, the row and column anchors. The unrestricted problem allows the two anchors to split differently from cell to cell. The seven-column example below admits four refinements, the most possible even with this freedom. [Morgan and Uddin, §4 and Table 3](https://doi.org/10.1214/aos/1032526963) · [Morgan's later account, §1.3](https://doi.org/10.1080/00401706.1998.10485561)

Suppose at least two factors can be refined and designate two of them as anchors. Their full and coarse levels label the rows uniquely by $(a,t,b)$, where $a,b$ are the respective coarse values and $t$ is the first fine bit. At each fixed $(a,b)$ the two rows have opposite second fine bits as well, by the reversed mixed grid. The second fine bit thus equals $t\mathbin{\mathrm{xor}}S_{ab}$ for a 4-by-4 binary matrix $S$. Flipping the fine labels inside any anchor coarse level flips a row or column of $S$. Clearing its first row and column gives 512 possibilities. The checker enumerates all of them up to permutations of the coarse values on each axis and interchange of the anchors. The ten orbit sizes are 1, 16, 24, 72, 144, 9, 72, 96, 72 and 6.

Make a bipartite graph whose vertices are the eight full levels of each anchor. A row is an edge joining its two full levels. Each vertex has degree four. An additional coarse column must color the edges so that all four colors occur once at every vertex. Its four labels on the edges at the first left vertex can be put in a fixed order by renaming this column’s values. The checker tries all permitted color permutations on each left vertex, rejecting a repeated color on a right vertex. For each pair of resulting colorings it checks that every color intersection has exactly two rows. Mutually compatible sets then cover all possible additional coarse columns. Fixing the ordering of the selected colorings counts each set once.

Across the ten sign representatives there are 32,456 normalized colorings and 148,646 compatible sets of four additional columns. Every one of these sets contains three rows agreeing on a coarse column such that each pair also agrees on another coarse column. To refine their common column, each pair would have to receive opposite fine bits, because equal fine bits would repeat a full-by-coarse cell. Three binary digits cannot all be different. This rules out six fully refinable factors.

For the partial-refinement problem the verifier tests each prospective refined column separately. In each eight-row coarse cell, a permissible four-row half must contain exactly one row at each level of all other coarse factors. Its complement then has the same property. Pinning the least row in the selected half leaves all 35 unordered possibilities. Each coarse cell can be split independently, and each mixed grid uses only one fine column. At six coarse columns, 146,352 normalized sets admit just the two anchor refinements, 2,240 admit three, and 54 admit four. Intersecting the eligible neighbors of each quartet exhausts the seven-column candidates. Their counts for two, three and four refinements are 27,090, 540 and 18. Checking each possible additional neighbor gives zero eight-column candidates with two refinements. Any larger array with two refinable columns could retain these anchors on restriction to eight columns. These counts refer to normalized candidates with designated anchors.

## The other sharp cases

To realize four refinements at width seven, let $a,b,c,d,e$ vary independently in the binary field. The seven coarse columns have the following pairs of bits, interpreted as $u+2v$ for a pair $(u,v)$.

$$
(d,e),\ (a,b),\ (a+c+e,b+d+e),\ (a+c+d+e,b+c+e),\ (a+d+e,b+d),\ (a+d,b+e),\ (b+c+d,a+e).
$$

Give columns 1, 2, 5 and 6 the fine bits $1+c,1+c,1+c+e,1+c+d$, respectively. All 21 coarse grids have multiplicity two, and all 24 required mixed grids have multiplicity one. Deleting column 7 attains the width-six bound.

For width nine, let $U=\mathbb F_8$ and choose a binary plane $W\subset U$. In the five-dimensional space of binary linear functionals $U\oplus W$, use $U\oplus0$ for one full column. Two of its coordinates give its coarse value. Each $t\in U$ gives a further coarse column from a basis of $\{(tw,w):w\in W\}$. Any two of these planes meet only at zero, and each meets $U\oplus0$ only at zero. Evaluation on the 32 rows therefore gives four independent bits for each coarse pair and five for each full-by-coarse pair. Delete one coarse factor to attain the width-eight bound.

Finally, suppose ten coarse columns exist. Fix a row and let $h$ count agreements with it for each other row. Every coarse column has seven other rows at the specified level, and any two have exactly one other row in their joint cell. Thus $\sum h=70$, $\sum h(h-1)=90$, and $\sum(h-2)(h-3)=90-4(70)+6(31)=-4$. Each summand is nonnegative for integral $h$.

## Reproduce

Run `python check.py` in this folder with Python 3.10 or newer. It builds the examples and tests their grids, then exhausts all normalized signs, colorings and compatible extensions. The five-column witness has 20 directed grids and 640 singleton cells. The seven-column witness has 24 directed grids and 768 singleton cells. The classification and its final profile use integer arithmetic throughout. [Exact verifier](check.py)

Run `lake build` from the repository root. Lean checks the five-column construction, the anchor normal form and the local triangle and degree obstructions. It also checks the required coarse and mixed grids of the explicit seven- and nine-column examples. All ten axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The global exclusion uses the Python enumeration and the written coverage argument. The full theorem is labeled **exact check, not lean checked yet**. [Lean proof](Proof.lean)
