# Independent checks on the eleventh coefficient

Write \(q=2d,\ v=\tanh K,\ t=1/q\). All statements below concern formal coefficients for the nearest-neighbor spin-\(\pm1\) model. The printed data are from [Butera and Pernici, arXiv:1209.3592v1](https://arxiv.org/pdf/1209.3592v1). The checks use no estimated critical points or assumed critical exponents.

**Result.** With Table I as input, the coefficient of \(t^{11}\) in \(1/(qK)\) is \(361602746969/22275\), exceeding the value in (12) by \(44136041/5\). The coefficients in \(qK\) and \(qv\) are \(-8004275\) and \(-44136041/5\). A second test shows that **the higher susceptibilities in Tables IV–X alone suffice in place of Table I**, together with a small, independent enumeration of lattice subsets. The two sets of printed data could share systematic errors. The evidence concerns consistency of the preprint and does not establish those input polynomials from first principles.

Run both scripts in the Checks directory with Python 3.10 or later. They use the standard library only.

    python3 -B independent.py
    python3 -B higher.py

The corresponding text files give the expected output. The code checks exact rational identities. The arithmetic and finite enumerations here are separate from any proof-assistant verification.

## Graph check by eliminating spins

For the zero-field correlation matrix \(G\) write \(W=\mathbf1^\top G^{-1}\mathbf1\). If a degree-two spin \(U\) has neighbors \(X,Y\) and edge variables \(s,b\), summing over \(U\) adds a bond \(sb\) between its neighbors, allowing parallel bonds. Its conditional expectation is \(aX+cY\), with
\[
 a=\frac{s(1-b^2)}{1-s^2b^2},\qquad c=\frac{b(1-s^2)}{1-s^2b^2}.
\]
The residual is orthogonal to all retained spins. Changing basis to that residual and the retained coordinates gives
\[
 W_{\rm old}-W_{\rm new}
 =\frac{(1-a-c)^2}{1-a^2-c^2-2acG_{XY}}
 \equiv 1-2s-2b+2sb+2sbG_{XY}\pmod{s^2,b^2}.
\]
In a theta graph let \(A,B\) be the branch vertices. To contribute the product of all edges, \(G_{XY}\) in this difference would need the remaining edge set, with boundary \(\{A,B\}\triangle\{X,Y\}\). Spin flips at individual vertices force boundary \(\{X,Y\}\) in \(G_{XY}\), so this is impossible. The constant multiplying \(sb\) misses at least one remaining edge. Hence contraction preserves the full squarefree coefficient. At the end there are three parallel bonds \(u_1,u_2,u_3\) and
\[
 W=1+\prod_i(1-u_i)/(1+u_i).
\]
The coefficient is \(-8\). The same calculation for cycles adds \(2\) per contraction because the remaining graph is a path of correlation equal to its edge product. Two parallel bonds contribute \(4\), giving \(2L\) on a cycle of length \(L\). For the next cycle term, use the row sum of \(G\) on the uniform cycle. Removing the vertex and single-edge terms leaves \(2L v^L(1-v)/((1-v^L)(1+v))\), of next coefficient \(-4L\).

The support classification in Section 8 follows from the following observations. Only single edges or connected supports without a cut vertex enter the inverse susceptibility. In a cyclic block every axis occurs at least twice. A block other than a cycle contains a theta by adding a chord or an exterior path to a cycle. Every coordinate separating its endpoints occurs on all three paths. Thus with at most one extra edge beyond two per axis, the endpoints differ by a unit step, and all other coordinates occur in opposite pairs within single paths. Any further ear would need an old axis to join distinct old vertices, which exceeds the budget. This excludes additional supports in the two top degrees.

### Counting directly with open chords

A self-avoiding cycle using each axis twice corresponds to a pairing with connected crossing graph. A closed proper consecutive interval disconnects the graph. Conversely for a disconnected graph, consider the component containing the first endpoint. A chord outside it has both ends in a single circular gap of this component. Otherwise the two arcs of that chord separate the component into nonempty groups that cannot cross. An occupied gap is therefore a closed proper interval.

The program scans endpoints in order. Among open chords, the components already joined by crossings form consecutive blocks in order of opening. Opening appends a singleton. Closing a chord joins its block to every later block, since each later open chord crosses it. No earlier block is joined. These rules prove the block invariant by induction. A closure within a block of size \(j\) has \(j\) choices. A component with no remaining open chord can never meet another and must finish the scan. This counts connected pairings \(a_n\) without the composition recurrence. A path with \(i\) paired transverse axes and one separating step has \(a_{i+1}\) patterns upon appending a dummy partner of that step. A forbidden interval or its complement avoids the dummy, so this is exactly the no-return condition.

For oriented cycles, assigning signed distinct axes contributes \(2^n(d)_n\), monic in \(q\). Dividing by \(2L\) cancels the leading weight. For theta graphs order the three transverse counts \(i\le j\le k\), \(i+j+k=n-2,\ j>0\). Choose the positive orientation of the separating axis. Its leading factor is \(1/2\) relative to \(q\). The paths use disjoint transverse axes and can only meet at the endpoints. Divide by the factorial of each multiplicity of equal path lengths. At \(n=11\), the cycle and theta counts give
\[
 [q^{11}v^{22}]H=4342263000,\qquad
 [q^{10}v^{21}]H=-405203796-60483904=-465687700,\quad H=1/\chi_2.
\]
Even the coarser divisor \(2\cdot3!\) with arbitrary integral squarefree weight precludes the denominator five required by the printed (12).

### Forward calculation

The full Table I is transcribed in increasing powers of \(q\). At \(q=0,2,\ldots,40\) the program takes the univariate reciprocal in \(v\), then interpolates each row by Newton differences. These 21 samples suffice since the order-\(m\) row has degree at most \(m\) before cancellations. The exact chain values, integrality at the samples, reduced degree bounds and all available leading diagonals agree. With \(y=qv\), solve \(H(ty,1/t)=0\) successively from the initial term \(1-y\), then use \(\operatorname{atanh}(ty)/t\) and its reciprocal. Equation (12) enters only at comparison. The printed series would require the missing sum \(19427012541/5\), versus \(3876575300\) from graphs. No twelfth-order reconstruction follows.

## A separate certificate using higher susceptibilities

The file higher.dat tabulates \(\chi_4,\ldots,\chi_{16}\) from Tables IV–X. Each row gives the index, \(m\), then coefficients in ascending powers \(q^1,\ldots,q^m\) or the constant when \(m=0\). The two duplicated minus signs in the extracted text of the \(\chi_4\), \(m=18\) row are read as single minuses on \(q^{12}\) and \(q^7\). The test verifies a candidate from Table I and proves it unique in the range needed. Thus the dependence on Table I can be eliminated, even though testing a supplied candidate is faster than solving for every unknown.

### Large powers of q

Let \(M\) be the magnetization, \(h(M)\) the inverse field, and \(z=M^2\). For \(k\ge2\),
\[
 [v^m q^k]\,h(M)/M=(1-z)^{2k-1}Q_{m,k}(z),\qquad \deg Q_{m,k}\le m-2k.
\]
Negative degree means zero. Here is a derivation.

Use the finite-graph Legendre transform of the pressure with separate fixed means \(M_i\). Relative to independent spins of those means, tilt by
\[
 \exp\left(\sum_e K_e\sigma_i\sigma_j+\sum_i b_i(\sigma_i-M_i)\right)
\]
with \(b_i\) chosen to preserve all means. The Legendre correction equals minus the log of this weight's expectation. Equating the two conditional expectations of the weight at \(\sigma_i=\pm1\) determines the order-\(s\) coefficient of \(b_i\) with multiplier 2. By induction it has total degree at most \(2s-1\) in the means. Indeed, assigning degree one to spins and means, a lower-order field times its centered spin costs at most twice its coupling order, as does a bond. The conditional difference removes at least one spin degree. Averaging over the remaining independent spins cannot increase degree. Consequently the order-\(m\) Legendre correction has degree at most \(2m\), also after \(K_e=\operatorname{atanh}v_e\).

Corrections add across a shared cut vertex. The two preserving weights multiply, since each has constant conditional expectation at the shared spin, and the log normalizations add. Disconnected components likewise add. Upon fixing one mean at either sign one, its incident bonds become fields on the neighbors and contribute only terms linear in those couplings to the transform. This follows directly by absorbing the fields into the neighboring \(b_i\) in the tilt, or by continuity of the polynomial coefficients. Thus a coefficient involving at least two distinct bonds is divisible by \(\prod_{i\text{ in support}}(1-M_i^2)\).

A block using \(a\) axes has at least \(2a\) vertices. Start with a cycle and add ears. An ear introducing \(b\) new axes needs at least \(2b\) new-axis steps and at least one old-axis step to join distinct vertices, hence adds at least \(2b\) vertices. While any outside vertices remain, some outside component has two distinct attachments by absence of a cut vertex. Remaining chords introduce no new axes. Embedding counts have degree at most \(a\) in \(q\), by assigning distinct axes. At fixed order these arguments apply on sufficiently large periodic boxes without wraparound. Setting all means equal, the \(q^k\) term of the transform per site therefore has a factor \((1-z)^{2k}\) and degree at most \(m\) in \(z\) by spin symmetry. Differentiating with respect to \(M\) gives the displayed identity.

By Lagrange inversion the coefficient of \(z^i\) in \(h/M\) is
\[
 \frac1{2i+1}[u^i]\left(\sum_{j\ge0}\frac{\chi_{2j+2}}{(2j+1)!}u^j\right)^{-2i-1}.
\]
We have \(i=0,\ldots,7\). The program verifies all accessible vanishing and degree identities. At order \(m\), varying a single \([v^m q^k]\chi_2\) by \(\delta\) changes the corresponding inverse field divided by \(M\) by
\(-\delta(1-z)\operatorname{atanh}(M)/M\), by differentiation at \(v=0\). After removing \((1-z)^{2k-1}\), this has nonzero coefficient at every nonnegative degree for \(\delta\ne0\). Take degree \(\max(0,m-2k+1)\). It is at most seven for \(k\ge5,\ m\le15\), and for \(k\ge m-11,\ 16\le m\le20\). Thus each such coefficient is uniquely determined from the earlier rows and higher susceptibilities. Previously omitted terms with \(m-k>11\) never affect the required strip since every other factor has nonnegative order minus degree in \(q\).

The same test resolves the two ambiguous signs of the extracted fourth-susceptibility row. At \(m=18\) and either \(k=7\) or \(k=12\), simultaneously vary \(\chi_2\) and \(\chi_4\) in that entry. After removing the saturation factor, their responses are proportional respectively to \(A=(1-z)^{2-2k}\operatorname{atanh}(M)/M\) and \(A(\operatorname{atanh}M)^2\). The program checks that the two coefficient vectors at degrees \(r,r+1\), \(r=\max(0,19-2k)\), have nonzero determinant. The printed data with single negative signs satisfy both conditions.

### Resolving the remaining four powers

For \(1\le m\le15\), take \(d=1,2,3,4\). Write \(P_m(z)\) for the \(v^m\) coefficient of pressure per site, now with **\(z=\tanh^2 h\)**. Expanding around independent spins gives degree at most \(m\) because \(m\) bonds involve at most \(2m\) spin factors. For odd \(m\), \(P_m(0)=0\) by bipartiteness. Tables IV–X determine its Taylor expansion through \(z^8\) except for the constant and the multiplier \([v^m]\chi_2\) of \((\operatorname{atanh}\sqrt z)^2/2\).

Independently compute the Taylor polynomial at \(z=1\) through degree seven. Down spins have activity \(x=\exp(-2h-4dK)\) with pair weight \(w=\exp(4K)\) for adjacent occupied sites. Include the background pressure \(h+dK\). For every connected set \(S\) of at most seven sites modulo translations, sum
\[
 \sum_{T\subseteq S}(-1)^{|S|-|T|}
 \log\sum_{U\subseteq T} x^{|U|}w^{e(U)}
\]
where \(e(U)\) counts internal edges. This extracts exactly the terms using all sites of \(S\). Disconnected supports vanish by additivity and larger sets cost at least eight powers of \(x\). The program grows sets from their least site, encoding coordinates in base 32, which separates all displacements at this size. Every connected set can be grown this way along a rooted spanning tree. With \(u=e^{-2h}\), invert \(1-z=4u/(1+u)^2\) by Lagrange inversion.

Subtract this Taylor polynomial from \(P_m\) and divide by \((1-z)^8\). Degrees above \(m-8\) vanish. At odd \(m\) a single positive degree through eight fixes the unknown multiplier. At even \(m\le14\) the first two available vanishing coefficients fix both unknowns. The script divides by the exact nonzero determinants and checks every remaining equation. These four evaluations determine the remaining powers \(q^1,\ldots,q^4\) uniquely, since there is no constant and the four \(q\)'s are distinct and nonzero. Induction now fixes every entry needed through order eleven.
