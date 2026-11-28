STATUS: PROVED

# A difference cube determines its group

For every dimension $n\ge3$, two isotopic difference cubes arise from equivalent difference sets. Allowing a permutation of the coordinate axes also permits inversion of the difference set. In particular, difference cubes over nonisomorphic groups cannot be equivalent. These give, respectively, affirmative and negative answers to Vedran Krčadinac's Questions 5 and 6. [2023 Dagstuhl lecture, slide 37](https://web.math.pmf.unizg.hr/acco/conf/Dagstuhl-HigherDimensional.pdf) · [Krčadinac, Pavčević and Tabak, Section 3](https://doi.org/10.26493/1855-3974.3222.e53)

Let $D$ be a nonempty proper difference set in a finite group $G$. The entry at $(x_1,\ldots,x_n)$ is one precisely when $x_1\cdots x_n\in D$. An isotopy relabels each axis independently. A paratopy also permutes the axes. Two sets $D\subset G$ and $E\subset H$ are equivalent when some group isomorphism $f:G\to H$ sends $D$ to a left translate of $E$. The argument applies to arbitrary finite groups, including nonabelian groups.

**The separation of translates.** Let $k=|E|$, and let $\lambda$ be the number of expressions $g=t^{-1}u$ with $t,u\in E$ for each $g\ne1$. This counts exactly the elements $t\in E$ with $tg\in E$. Choose $a\in E$ and $b\notin E$. For $g=a^{-1}b$ the element $a$ is missing from this count, so $\lambda<k$. Distinct rows of the square incidence matrix $A_{i,z}=[zi\in E]$ have inner product $\lambda$, and each row has squared norm $k$. Thus $A A^T=(k-\lambda)I+\lambda J$ is positive definite, where $J$ is the all-ones matrix. The rows and the columns of $A$ are each distinct. Hence both left and right translates have distinct labels.

## One adjacent pair recovers the multiplication table

In the three-dimensional cube $[xyz\in D]$, fixing $x,y$ gives the subset $(xy)^{-1}D$ of possible $z$. Thus two pairs $(x,y)$ and $(x',y')$ have identical fibers exactly when $xy=x'y'$. The same argument with the free coordinate first gives the right translate $D(yz)^{-1}$. These facts hold for equalities of fibers as literal subsets, regardless of how the elements within the free coordinate are labeled.

Suppose the two cubes match after independent coordinate bijections and a permutation of three axes. The paths formed by three positions in the source and target each have two edges on the same three vertices. They have a common unordered edge. Pick its two coordinates and call them $x,y$ in their source order. The remaining coordinate lies at an end in both products. Its bijection preserves equality of fibers, so for the maps $\alpha,\beta:G\to H$ in the chosen two coordinates there is a bijection $\theta:G\to H$ satisfying

$$\theta(xy)=\alpha(x)\beta(y)\quad\text{or}\quad\theta(xy)=\beta(y)\alpha(x).$$

Indeed the target product of the two labels is a well-defined function of $xy$, and equality of fibers in the reverse direction gives injectivity. Every target product occurs by surjectivity of the two coordinate maps.

In the forward case, put $a=\alpha(1)$, $b=\beta(1)$, and $f(t)=a^{-1}\theta(t)b^{-1}$. Substituting $x=1$ and $y=1$ gives

$$\alpha(x)=a f(x),\qquad\beta(y)=f(y)b,\qquad f(xy)=f(x)f(y).$$

Hence $f$ is an isomorphism. This is Albert's group-isotopy argument. The reverse case is the same calculation in the opposite group $H^{\mathrm{op}}$, yielding an anti-isomorphism. [Albert, *Quasigroups. I*](https://doi.org/10.1090/S0002-9947-1943-0009962-7)

Now fix the remaining source coordinate to the identity and its image to the corresponding target value. On this slice the source tests membership of $xy$ in $D$. The target tests membership of $a'f(xy)b'$ in $E$ for fixed $a',b'\in H$, in either orientation, using $f$ as an isomorphism or anti-isomorphism respectively. Therefore $f(D)$ is a two-sided translate of $E$. An inner automorphism absorbs a right translation into the allowed left translation: if $f(D)=uEv$, then conjugating by $v$ gives $v f(D)v^{-1}=vuE$. In the anti-isomorphism case compose with inversion, so $D^{-1}$ is equivalent to $E$ by a group isomorphism.

For $n>3$, fix all but three source coordinates to the identity. Their images are constants in the target product. In the resulting three-variable expression absorb each intervening constant into one of the three coordinate bijections by left or right multiplication. The three-dimensional argument now applies. When the axes have not been permuted the selected pair has forward orientation, so $D$ itself is equivalent to $E$.

Conversely, if $f:G\to H$ is an isomorphism with $f(D)=aE$, applying $x\mapsto a^{-1}f(x)$ in the first coordinate and $f$ in the others gives an isotopy. Inverting all coordinate values and reversing their order transports the cube of $D$ to the cube of $D^{-1}$ because $(x_1\cdots x_n)^{-1}=x_n^{-1}\cdots x_1^{-1}$. This proves the claimed classifications in both directions.

## The entire autotopy group

For an isotopy with coordinate bijections $\alpha_i$, write $a_i=\alpha_i(1)$, $b_i=a_{i+1}\cdots a_n$, with $b_n=1$ and $b_0=a_1\cdots a_n$. Normalize the coordinate maps by $\beta_i(x)=b_{i-1}^{-1}\alpha_i(x)b_i$. Each sends $1$ to $1$, and their product tests membership in $b_0^{-1}E$. For any adjacent pair $i,i+1$, leave a third variable free and set every remaining variable to $1$. The argument using equality of fibers gives $\theta(xy)=\beta_i(x)\beta_{i+1}(y)$. By normalization $\beta_i=\beta_{i+1}=\theta$ and this map is a group isomorphism. Applying this to every adjacent pair shows that all normalized maps are the same isomorphism $f$, with $f(D)=b_0^{-1}E$.

In an autotopy $E=D$, so $f$ is a multiplier. Given $f$, the element $b_0$ is unique by triviality of the left translation stabilizer of $D$. The other $b_1,\ldots,b_{n-1}$ may be chosen arbitrarily and determine all $\alpha_i$. Write $M$ for the multiplier group of $D$. Hence the autotopy group has order $|G|^{n-1}|M|$. The authors' Theorem 3.4 constructs a subgroup isomorphic to $G^{n-1}\rtimesM$ of exactly this order, so it is the full autotopy group. [Source theorem](https://arxiv.org/abs/2304.05446)

## Example and verification

Krčadinac, Pavčević and Tabak recorded two inequivalent $(27,13,6)$ difference sets in the nonabelian group $C_9\rtimes C_3$ whose cubes are equivalent in dimensions three and four. The general theorem implies the same equivalence in every dimension at least three, and excludes isotopy in every such dimension. The exact verifier constructs an inverse pair with these properties, tests all 54 automorphisms against every translate, and compares all 19,683 entries of the three-dimensional cubes. It also tests all independent label permutations in the two groups of order four. [Previously known example](https://doi.org/10.26493/1855-3974.3222.e53) · [Run the finite examples](check.py)

Lean proves both answers in all dimensions at least three from the original one-sided difference count. The main theorems are `DifferenceCube.original_isotopy` and `DifferenceCube.original_paratopy`. The final statements allow an arbitrary source subset. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The converse constructions and the full autotopy-group computation are proved in writing above. Run `python check.py` in this folder to reproduce the finite examples. From the repository root, run `lake build` to check every proof, or `lake env lean -DwarningAsError=true difference-cube-reconstruction/Proof.lean` for this result and its axiom reports. [Lean proof](Proof.lean)

The classical input on group isotopy is due to Albert. Tabak's 2026 paper also identifies the translates forming individual sides of a three-dimensional difference cube, with the acting group specified. Bahmanian, Krčadinac, Relić and Suda compute a full autotopy group in a 16-point example while studying a different development construction. We found no previous general answers to the two questions in a citation and terminology search on 28 November 2026. [Albert](https://doi.org/10.1090/S0002-9947-1943-0009962-7) · [Tabak, Propositions 6–8](https://doi.org/10.1007/s10801-026-01585-w) · [Propriety-three designs, Example 3.7](https://arxiv.org/abs/2510.17337)
