# Proof of the sharp barrier for joint matching

Use the definitions in the statement. Write \(\|\cdot\|\) for Euclidean operator norm or vector length, \(b=\sqrt{\log d/d}\), and
\[
 I(T)=-\frac{1}{2d}\log\det T
\]
for a positive definite matrix with identity diagonal blocks of size \(d\). The denominator always uses the size of **one** block. Constants below may depend on the fixed parameters only.

Earlier arguments for two models suggested the Gaussian scores, independent batches, and the reduction to a product of Gram matrices. We derive all the steps here. For several models we will control overlaps of candidate row tuples on every subset of their indices. A new rounding step is needed because arrays of weights with unit vertex sums may fail to be mixtures of complete matchings. For example, on three lists labeled \(0,1\), give weight \(1/2\) to each even-parity triple and zero to the rest. Every vertex has weight one, yet the complement of every supported triple has odd parity. On the spectral side, the key is to bound the cost of the leading eigenvalues by tracing a subspace separately in each model.

## 1. The outer bound for joint matching

Fix a layer. Multiply every row by \(\sqrt d\) and regard it as a column. Every column so obtained is uniform on the sphere of radius \(\sqrt d\), and the empirical second moment within each frame is \(I_d\). The matrix \(S\) of a signed matching is the average of \(zz^{\mathsf T}\) over its \(n\) stacked tuples of signed scaled rows. It is positive semidefinite with identity diagonal blocks. Every such matrix on \(s\) blocks has norm at most \(s\). Indeed it is a Gram matrix of \(s\) isometries concatenated horizontally, by taking its positive square root. The triangle and Cauchy–Schwarz inequalities give the bound. In particular \(\mathcal S_{d,k}(\rho)\) is compact, since the full determinant has a positive lower bound for fixed \(d\), and the spectral upper bound prevents convergence to a singular matrix.

For \(s\) blocks, consider a positive definite test \(T\) with identity diagonal blocks. The log likelihood of \(N(0,T)\) relative to independent standard normals is
\[
 \ell_T(z)=d I(T)+\tfrac12 z^{\mathsf T}(I-T^{-1})z. \tag{1}
\]
Here and below an unsubscripted identity matrix in matrix expressions has the required size. If \(T\succeq bI\) and \(z\) consists of independent scaled sphere samples, then
\[
 \mathbb E\exp(\ell_T(z))\le \exp(O_k(1/b)).
 \tag{2}
\]
In fact let \(R\) have the length distribution of a standard \(d\)-normal. Then
\(\mathbb E(R-\sqrt d)^2\le \mathbb E(R^2-d)^2/d=2\)
and \(0\le 1-\mathbb ER/\sqrt d\le1/d\) by expansion. Multiply the blocks independently by copies of \(R/\sqrt d\) to get a standard normal vector. Conditional averaging over the radii leaves each within-block quadratic term unchanged and multiplies cross terms by \((\mathbb ER)^2/d\), within \(2/d\) of one. Each term before this multiplication is \(O(d/b)\) in absolute value. Jensen's inequality and the normal likelihood identity prove (2).

Fix a subset \(A\) of \(s\ge2\) models and such a test. Call a tuple high if some signing gives \(\ell_T>d((s-1)\rho+b)\). Let \(Z\) be the largest number of row-disjoint high tuples, divided by \(n\). Counting all tuples and using (2) gives
\[
 \mathbb E Z\le n^{s-1}2^s\exp(O_k(1/b)-d((s-1)\rho+b))
 \le e^{-bd/2}
\]
eventually. Changing one of the \(sc\) independent orthogonal blocks changes \(Z\) by at most \(d/n=1/c\), since a packing loses at most \(d\) tuples. Thus
\[
 \Pr(Z>d^{-2})\le \exp(-\Omega_k(c/d^4)).
\]
For this concentration estimate expose the blocks one by one. Each increment of the conditional expectation is conditionally centered and bounded in absolute value by \(1/c\). A centered variable bounded by \(M\) in absolute value has exponential moment at \(t\) at most \(\exp(t^2M^2/2)\), since the second derivative of the log moment is a tilted variance at most \(M^2\). Iteration and exponential Markov optimization give the stated tail.

Use an operator norm \(d^{-3}\)-net in the test set of size \(\exp(O_k(d^2\log d))\), by partitioning the entry cube into cells of side \(d^{-3}/(kd)\) and taking a representative in each occupied cell. The same construction works for all the bounded matrix sets below. The union bound over the net and subsets costs failure probability at most \(e^{-2d^3}\) eventually. On the sphere tuples \(|\ell_T|/d=O_k(1/b)\) by (1) and the spectral bounds. The normalized score changes by at most \(O_k((b^{-1}+b^{-2})\|T-T'\|)\), by the inverse difference identity and integration of the log determinant derivative \(\operatorname{tr}(U^{-1}(T'-T))\) along \(U=(1-t)T+tT'\). In every complete matching the high tuples for a net test form a packing. Consequently for all tests, subsets and signed matchings the average of \(\ell_T/d\) is at most
\[
 (s-1)\rho+b+O_k(d^{-2}/b+d^{-3}/b^2)\le (s-1)\rho+2b. \tag{3}
\]

For the observed \(S\) use \(T=(1-b)S_A+bI\). The average in (3) is
\[
 I(T)+\frac1{2d}\operatorname{tr}((I-T^{-1})(S_A-T))\ge I(T).
\]
Indeed \(\operatorname{tr}((I-T^{-1})T)=0\), and each eigenvalue \(x\) of \(S_A\) contributes \(b(1-b)(x-1)^2/((1-b)x+b)\) to the trace displayed. For any \(U\succ0\),
\(I((1-t)I+tU)\le t I(U)\) for \(0\le t\le1\) by scalar convexity of \(-\log\) on its eigenvalues. Hence
\[
 I+\frac{\rho}{\rho+2b}(1-b)(S-I)\in\mathcal S_{d,k}(\rho)
\]
and is within \(O_{k,\rho}(b)\) of \(S\). The same shrinkage works for all subsets because \(s-1\ge1\).

## 2. Rounding sparse fractional matchings

We give a quantitative rounding argument for use in the reverse inclusion. Think of \(k\) lists of \(m\) items as vertex classes, with edges \(e\) consisting of one vertex from each class. The degree of a vertex is the sum of incident weights, and the codegree of two distinct vertices is the sum over edges containing both. For background on the use of small codegrees in hypergraph matching see [Pippenger and Spencer, *Asymptotic Behavior of the Chromatic Index for Hypergraphs*](https://doi.org/10.1016/0097-3165(89)90074-5). We prove the weighted estimate needed here directly.

Suppose weights \(w_e\ge0\) have degrees at most one and codegrees at most \(\delta=e^{-bd/8}\). There is a random complete matching whose inclusion probabilities \(q_e\) satisfy
\[
 \sum_e |q_e-w_e|\le m-\sum_e w_e+O_k(md^{-8}). \tag{4}
\]
The estimate is uniform in \(m\). Set \(\eta=d^{-8}\), \(p=1-\eta\), \(T_0=\lceil10\log(d)/\eta\rceil\). We build a partial matching in \(T_0\) rounds. Let \(w^t\) denote the current weights before round \(t\), starting at \(t=0\), retaining zero weights on deleted edges. All estimates for a round condition on its current state.

Independently activate each edge with probability \(\eta w_e^t\). Accept activated edges meeting no other activated edge, then delete every vertex touched by any activation. For each current vertex \(v\), its probability \(p_v\) of escaping this deletion is at least \(1-\eta=p\) by the degree bound. Independently thin the escaping vertices with retention probabilities \(p/p_v\) using fresh coins. Each vertex survives with probability \(p\). If \(P(U)\) denotes the probability that a set of current vertices all survive, then
\[
 P(U)=p^{|U|}\prod_{e:\,|e\cap U|\ge2}
 (1-\eta w_e^t)^{1-|e\cap U|}.
 \tag{5}
\]
This follows by comparing the probability of avoiding all incident activations with the product of the individual avoidance probabilities. For a surviving edge give it provisional weight \(w_e^t p/P(e)\), otherwise zero. Its conditional expected provisional weight is \(p w_e^t\). Trim vertices successively in fixed order, proportionally decreasing incident weights to sum to one whenever their sum exceeds one, to obtain \(w^{t+1}\). By (5) weights grow by a factor at most \(p^{1-k}\) in a round, so all codegrees through round \(T_0\) are at most
\[
 \delta_*=\delta p^{-(k-1)T_0}.
\]
This tends to zero faster than any inverse power of \(d\), since \(p^{-T_0}\le d^{21}\) eventually.

We bound the expected trimming. For \(|U|\le2k\), (5) gives \(1\le P(U)/p^{|U|}\le 1+O_k(\eta\delta_*)\). Indeed \(-\log(1-x)\le2x\) for \(0\le x\le1/2\), and summing \((|e\cap U|-1)_+ w_e^t\) costs at most the sum of codegrees over pairs in \(U\). Given survival of \(v\), the provisional degree has mean exactly the current degree. For incident edges \(e,f\) the contribution to its conditional second moment is
\[
 w_e^t w_f^t\,\frac{p P(e\cup f)}{P(e)P(f)}.
\]
When \(e\cap f=\{v\}\) the multiplier is \(1+O_k(\eta\delta_*)\), and in all cases it is bounded by a constant depending only on \(k\). For each \(e\) the sum of weights of \(f\) meeting it also outside \(v\) and containing \(v\) is at most \((k-1)\delta_*\). Thus the conditional variance is \(O_k(\delta_*)\). By Cauchy–Schwarz the expected positive excess over one is \(O_k(\sqrt{\delta_*})\), also before conditioning on survival since deleted vertices have degree zero. Trimming removes at most the sum of the original excesses, so its conditional expected mass is at most \(B=O_k(m\sqrt{\delta_*})\).

Consequently \(0\le p^t w_e-\mathbb E w_e^t\) for every edge and the sum of these deficits is at most \(t B\), by induction. Conditional acceptance probability is at least \(\eta(1-k\eta) w_e^t\) by the union bound on competing activations. Acceptances form a matching across rounds, since all touched vertices are deleted. Complete it arbitrarily using all vertices left **unmatched**, including deleted ones, which are equal in number in the \(k\) classes. Since \(q_e\ge\eta(1-k\eta)\sum_{t<T_0}\mathbb E w_e^t\),
\[
 \sum_e(w_e-q_e)_+
 \le m(k\eta+p^{T_0})+\eta T_0^2 B=O_k(md^{-8}).
\]
Here \(p^{T_0}\le d^{-10}\). Using \(\sum q_e=m\) proves (4). All choices may be made measurably by fixed orderings and independent uniform coins.

## 3. Realizing the joint determinant region

Fix a deterministic \(Q\in\mathcal S_{d,k}(\rho)\). Take \(D=1+20k^2\) and \(T=I+(1-Db/\rho)(Q-I)\) for large \(d\). It is within \(O_{k,\rho}(b)\) of \(Q\), and
\(I(T_A)\le (s-1)(\rho-Db)\) whenever \(s=|A|\ge2\).

Write \(\mathbb P_0\) for independent standard \(d\)-normals in \(k\) blocks and \(\mathbb P_T=N(0,T)\). For a stacked vector \(x\), use the weight
\[
 W(x)=e^{\ell_T(x)}\mathbf1_{\{\ell_{T_A}(x_A)\le\log H_s\ \text{for all }A,\ s=|A|\ge2\}},
 \qquad H_s=\exp(d((s-1)\rho-b)).
\]
Under \(\mathbb P_T\), each subset score minus \(dI(T_A)\) is distributed as
\(\tfrac12\sum_{\nu=1}^{sd}(\lambda_\nu-1)(Z_\nu^2-1)\)
where the \(Z_\nu\) are independent standard normals and \(\lambda_\nu\) are the eigenvalues of \(T_A\). This follows by whitening in (1), using \(\operatorname{tr} T_A=sd\). The log moment generating function at \(0\le t\le1/(2k)\) is at most \(k^3 d t^2\), by the Gaussian integral and
\(-\log(1-y)-y\le2y^2\) for \(|y|\le1/2\). The cutoff exceeds the mean by at least \((D-1)bd\), so using \(t=(D-1)b/(2k^3)\) gives a tail at most \(d^{-100k}\). Thus
\[
 \mathbb E_0 W=1-\tau,\qquad 0\le\tau\le d^{-30} \tag{6}
\]
eventually by the union bound. Critically, for \(W_A(x_A)=\mathbb E_0[W\mid x_A]\) we have
\[
 W_A\le 1\quad(s=1),\qquad W_A\le H_s\quad(s\ge2).
 \tag{7}
\]
Integrating the uncut likelihood gives the marginal likelihood, which equals one in a singleton block. The corresponding cutoff for \(s\ge2\) is already determined by \(x_A\).

### Independent Gaussian lists

Take \(k\) independent lists each of \(m\) independent standard normals in \(\mathbb R^d\), where \(m\ge c/(2d^7)\). For each edge \(e\) of Section 2 put \(u_e=W(x_e)/m^{k-1}\) for the stacked observations on its vertices. Write \(D_v\) for a degree and \(C_{vw}\) for a codegree in these weights. The mean total mass is \(m(1-\tau)\). Two edges sharing vertices in exactly the nonempty set of classes \(A\) have expected product of **unscaled** weights \(\mathbb E_0 W_A^2\), by conditioning on the shared observations. This is at most one for a singleton, and at most \(H_s\) otherwise by (6)–(7), including identical edges. Put
\[
 \xi=\sum_{s=2}^k {k\choose s} H_s/m^{s-1}\le e^{-bd/2}
\]
for large \(d\), since the exponential slack beats any fixed polynomial. Then
\[
 \mathbb E D_v=1-\tau,\qquad
 \mathbb E D_v^2\le1+\xi,\qquad
 \mathbb E\sum_{v<w} C_{vw}^2\le {k\choose2}m\xi . \tag{8}
\]
For the second bound, edges both incident to \(v\) with shared set \(A\) containing its class have at most \(m^{2k-s-1}\) ordered choices, weighted by \(m^{-2(k-1)}\). For the third, at most \(m^{2k-s}\) ordered pairs share exactly \(A\), counted for at most \({k\choose2}\) vertex pairs. A fixed vertex order is used in the sum.

Trim degrees exceeding one as in Section 2. Also remove all edges incident to a vertex pair with original codegree above \(\delta=e^{-bd/8}\). The total removed mass has expectation at most
\[
 km\sqrt{\xi+2\tau}+\delta^{-1}{k\choose2}m\xi=O_k(md^{-15})
\]
by (8), since \(\mathbb E(D_v-1)^2\le\xi+2\tau\). Apply (4) to the remaining weights, conditional on the lists. For the conditional inclusion probabilities of the resulting complete matching we get
\[
 \mathbb E\sum_e|q_e-u_e|=O_k(md^{-8}). \tag{9}
\]
Indeed the mean deficit of the trimmed total relative to \(m\) is \(m\tau\) plus the expected removed mass.

Replace each observation by \(X^\circ=\sqrt d X/\|X\|\) (arbitrary scaled unit vector at zero), and denote the corresponding stacked tuple by \(x_e^\circ\). The matched empirical second moment \(Z=m^{-1}\sum_{e\ {\rm matched}}x_e^\circ(x_e^\circ)^{\mathsf T}\) satisfies
\[
 \|\mathbb EZ-T\|=O_k(d^{-1/2}). \tag{10}
\]
In fact replacing \(q_e\) by \(u_e\) in its conditional mean costs \(O_k(d^{-7})\) in the unconditional mean by (9) and the outer product norm \(kd\). The resulting expectation equals \(\mathbb E_0[W x^\circ(x^\circ)^{\mathsf T}]\) since there are \(m^k\) edges. Removing the cutoff under \(\mathbb P_T\) costs at most \(kd\tau\). For any block \(X\) the second moment matrix of \(X^\circ-X\) is at most \(2I_d/d\) by the radial estimate in Section 1 and rotational invariance. Each of \(X,X^\circ\) has second moment \(I_d\). Testing a block of the outer product against unit vectors and replacing its two factors one at a time costs at most \(2\sqrt{2/d}\) by Cauchy–Schwarz. The block matrix error is bounded by \(k\) times the maximum block error, proving (10).

### From lists to frames

Partition the \(c\) orthogonal blocks of each model into \(N=d^7\) corresponding batches with sizes \(m\) differing by at most one. Eventually \(m\ge c/(2N)\). For any fixed row position within the blocks of a batch, the \(k\) lists of scaled sphere rows become independent Gaussian lists on multiplication by fresh independent radii divided by \(\sqrt d\). Match by the preceding procedure, so normalization recovers the original scaled rows. Index the tuples by the first list, keeping its order. The union over row positions gives ordinary permutations within the batch with the first model fixed. Its joint Gram matrix normalized by \(m\) on the original frames is exactly the average of the \(d\) matrices \(Z\) in (10), because the scaled rows include the factor \(\sqrt d\). Its mean therefore satisfies (10) regardless of dependence across row positions. Every batch matrix has entries in \([-1,1]\) by its identity diagonal blocks.

The batches are independent, using separate auxiliary randomness. The complete matrix is a weighted sum with weights \(m/c\) satisfying \(\sum_{\rm batches}(m/c)^2\le\max_{\rm batches}(m/c)\le2/N\). The moment argument of Section 1, using the tilted variance bound one for a variable in \([-1,1]\), shows that each entry misses its mean by more than \(d^{-3/2}\) with probability at most \(2\exp(-d^4/4)\). A union bound and the Frobenius norm give operator error at most \(k/\sqrt d\) outside this exception over entries. By (10) and the shrinkage, the constructed matrix is within \(O_{k,\rho}(b)\) of \(Q\). The probability over frames alone of nonexistence of such a matching is bounded by the same failure probability, as then every auxiliary outcome fails.

Use a \(d^{-3}\)-net within the compact target set as in Section 1. All estimates are uniform, so the union bound and triangle inequality give the desired approximation to every point by ordinary matching outside probability \(e^{-2d^3}\) eventually. Together with Section 1 and inclusion of ordinary among signed permutations, a union bound over \(L\) gives the joint matching theorem with failure probability at most \(2Le^{-2d^3}\le e^{-d^3}\). We use this single event in the rest of the proof.

## 4. Uniform reduction to the Gram matrices

For a probability vector \(p\), put \(w_i=\sqrt{p_i}\), \(A=w\otimes I_d\) (a vertical stack), \(D_p=\operatorname{diag}(w)\otimes I_d\), and \(K_p(S)=D_p S D_p\). This last matrix is a positive semidefinite contraction for any positive semidefinite \(S\) with identity diagonal blocks. Indeed with the isometry representation of Section 1 the quadratic form is bounded by \((\sum_i w_i\|v_i\|)^2\le\sum_i\|v_i\|^2\) on a vector with blocks \(v_i\). Define
\[
 M_p=A^{\mathsf T}K_p(S_L)\cdots K_p(S_1)A,\qquad
 f_p(S_1,\ldots,S_L)=d^{-1}\|I-M_p\|_F^2 .
\]
Here \(A\) is an isometry, so \(\|M_p\|\le1\).

For actual matchings let \(X_j=[w_i H_j^i]_{i=1}^k\) denote horizontal concatenation. The averaged weights are \(X_1A\), \(X_jX_{j-1}^{\mathsf T}/c\) and \(g A^{\mathsf T}X_L^{\mathsf T}/c\). Thus the masked product uses \(gM_p\) with \(K_j=K_p(S_j)\) replaced by \(Z_j=X_j^{\mathsf T}D_j X_j/c\). These independent matrices have means \(K_j\), and
\[
 \mathbb E_D(Z_j-K_j)^2=(a/c)K_j .
\]
Each row of \(X_j\) has norm one, so its outer product squares to itself. Centered mask entries have variance \(a\) and zero mixed moments across distinct rows, proving the identity.

Expand the product using \(K_j+(Z_j-K_j)\). Terms from different subsets of centered factors are orthogonal in expected Frobenius inner product, by conditioning on a layer where the subsets differ. A term with \(t\) centered factors has expected squared norm at most \(g^2d(a/c)^t\), by multiplying from the right starting at \(A\), using the displayed identity conditionally at each centered factor and contraction otherwise. Hence
\[
 0\le R-\|I-gM_p\|_F^2\le g^2d((1+a/c)^L-1)=dg(1-g).
\]
At a vertex all images before the final projection remain in its active copy, \(K_j=AA^{\mathsf T}\), and the upper variance bound is attained. Thus the unmasked product is \(gI_d\) and the loss is \(d(1-g)^2+dg(1-g)=d(1-g)\). Differencing squared norms using \(\|M_p\|\le1\) now gives, uniformly,
\[
 |E(P,p)-f_p(S_1,\ldots,S_L)|\le 6(1-g)\le 6La/c. \tag{11}
\]
For two tuples \(S,S'\), telescoping the contraction product gives
\[
 |f_p(S)-f_p(S')|\le4\|M_p(S)-M_p(S')\|
 \le4\sum_j\|S_j-S'_j\| . \tag{12}
\]
The first bound also holds with \(4\|M_p(S)-M_p(S')\|_F/\sqrt d\), by the Frobenius difference of squares.

It follows that the optimal value for any of the indicated compact sets of \(p\)'s differs by \(O_{k,L,a,\rho}(b)\) from minimizing the maximum of \(f_p\) over \(S_j\in\mathcal S_{d,k}(\rho)\). Indeed approximate either tuple layer by layer in the opposite set, once for all \(p\), using the joint matching theorem. Compactness and continuity ensure attainment.

## 5. How much can the leading eigenvalues cost?

Let \(S\succ0\) have \(k\) identity diagonal blocks. At the uniform probability vector \(K=S/k\). Let its largest \(d\) eigenvalues be \(u_1\ge\cdots\ge u_d\), and write the remaining \((k-1)d\) eigenvalues as \(v_1\le\cdots\le v_{(k-1)d}\). Each \(u_i\ge 1/k\) by the Rayleigh quotient on the \(d\)-dimensional first block (intersect it with the orthogonal complement of the first \(d-1\) eigenvectors). We claim
\[
 \sum_{\nu=1}^{(k-1)t} v_\nu
 \le t-\sum_{i=1}^t u_i\qquad(1\le t\le d). \tag{13}
\]
For each block take a \(t\)-dimensional space containing the projections onto that block of the first \(t\) eigenvectors, extending the span if needed. The direct sum of these spaces has dimension \(kt\), contains those eigenvectors, and the trace of the compression there is \(kt/k=t\) by the diagonal blocks. On removing the \(t\) eigenvectors, the trace remaining is at least the sum of the smallest \((k-1)t\) eigenvalues. Indeed any rank-\(m\) orthogonal projection has diagonal entries in \([0,1]\) summing to \(m\) in the eigenbasis, so its trace against \(K\) is at least the bottom \(m\)-term sum. This proves (13), with equality at \(t=d\) by total trace. In particular \(u_1<1\).

Form the increasing list \(z\) consisting of \(k-1\) copies of \((1-u_i)/(k-1)\) for each \(i\). Its prefix sums dominate those of \(v\) by (13) also at intermediate indices, since the prefix sums of \(v\) are convex in the index and those of \(z\) are linear between successive tested indices. The totals agree. Therefore \(\sum\log v_\nu\le\sum\log z_\nu\). Explicitly, apply the tangent upper bound for \(\log\) at \(z_\nu\), then sum \((v_\nu-z_\nu)/z_\nu\) by parts, using the decreasing weights \(1/z_\nu\) and nonpositive prefix differences. Inserting into \(\log\det S\) gives
\[
 \frac1d\sum_i J_k(u_i)\le\frac{I(S)}{k-1}. \tag{14}
\]
The identity diagonal blocks matter. For instance a positive diagonal \(K\) with eigenvalues \(0.9,0.6,0.25,0.25\) has trace two, yet violates (13) for \(k=d=2,\ t=1\).

## 6. Exact deterministic minimization

Write \(\bar p\) for the uniform point. We show that the deterministic minimum over \(\mathcal S_{d,k}(\rho)^L\), for the entire simplex or for \(\bar p\) alone, equals
\[
 V_d=\min_{\substack{r_i\ge0\\ \sum_{i=1}^d r_i\le d\rho}}
       \frac1d\sum_{i=1}^d h_{k,L}(r_i). \tag{15}
\]
The partial product comparison and summation argument below follow a proof about critical exponents of deep linear networks with Schatten norms (the Mathdisc result "The exponent p = 2L at which Schatten-p descent on deep linear networks attains its speed limit" (not published), Section 0). We prove the needed version in full.

Let \(t_i\) be the decreasing singular values of \(M_{\bar p}\) and \(u_{ji}\) the leading eigenvalues from Section 5 for \(S_j\). For \(1\le m\le d\),
\[
 \prod_{i\le m} t_i\le\prod_{j=1}^L\prod_{i\le m}u_{ji}.
\]
Indeed the map on \(m\)-fold exterior powers takes a wedge of vectors to the wedge of their images and respects composition. Give increasing orthonormal basis wedges the orthonormal inner product. On simple wedges it equals the determinant of pairwise inner products by multilinearity, so orthogonal maps induce isometries. A rectangular diagonal map acts by the corresponding products or zero on basis wedges. Thus by singular value decomposition the induced norm equals the product of the top \(m\) singular values. Submultiplicativity gives the inequality since both boundary maps have induced norm one.

Set \(x_i=L^{-1}\log t_i\) with \(\log0=-\infty\), \(y_i=L^{-1}\sum_j\log u_{ji}\). Their decreasing lists satisfy the prefix sum inequalities \(\sum_{i\le m}x_i\le\sum_{i\le m}y_i\) and are strictly below zero. Use
\[
 \psi(x)=J_k(\max\{1/k,e^x\}),\qquad -\infty\le x<0.
\]
It is nondecreasing and convex on finite arguments, since above the constant part its derivative is \((ke^x-1)/(2(k-1)(1-e^x))\), increasing from zero. For the finite \(x_i\), tangency bounds \(\psi(y_i)-\psi(x_i)\) below by \(\psi'(x_i)(y_i-x_i)\). The sum of these lower bounds is nonnegative, being the sum of the prefix differences of \(y-x\) multiplied by successive drops of the nonnegative decreasing weights \(\psi'(x_i)\), ending with a drop to zero. For infinite negative \(x_i\) the function is zero. Set \(r_i=\psi(x_i)\). Jensen across layers and (14) give
\[
 \frac1d\sum_i r_i=\frac1d\sum_i\psi(x_i)
 \le\frac1d\sum_i\psi(y_i)\le\frac1{Ld}\sum_{j,i}J_k(u_{ji})
 \le\frac1{L(k-1)}\sum_j I(S_j)\le\rho . \tag{16}
\]
Since \(\operatorname{tr}M_{\bar p}\le\sum_i t_i\) by singular value decomposition and \((J_k^{-1}(r_i))^L=\max(k^{-L},t_i)\le1\), we obtain
\[
 f_{\bar p}\ge d^{-1}\sum_i(1-t_i)^2\ge d^{-1}\sum_i h_{k,L}(r_i)\ge V_d.
\]

For the converse, take any feasible rates in (15), put \(u_i=J_k^{-1}(r_i)\), \(q_i=(ku_i-1)/(k-1)\), and set **every** layer matrix to have diagonal blocks \(I_d\) and all off-diagonal blocks \(\operatorname{diag}(q_i)\). On a subset of \(s\) blocks each coordinate contributes eigenvalues \(1+(s-1)q_i\) once and \(1-q_i\) with multiplicity \(s-1\). These are positive, and the determinant cost per \(s-1\) for that coordinate is
\[
 -\tfrac12\left(\log(1-q_i)+\frac{\log(1+(s-1)q_i)}{s-1}\right)\le J_k(u_i).
\]
Indeed concavity of \(\log(1+tq_i)\) and its zero value at zero make its ratio to \(t\) nonincreasing. This verifies every subset constraint, with equality of the per-coordinate costs for \(s=k\).

Now \(M_p\) is diagonal. For correlation \(q=q_i\) its entry is
\[
 \mathbb E\prod_{j=1}^L
 [q+(1-q)\mathbf1_{\{Y_{j-1}=Y_j\}}],
\]
where \(Y_0,\ldots,Y_L\) are independent labels with law \(p\). In the product expansion each label supplies two factors of the square root of its probability, including the boundary factors. Expanding the brackets gives nonnegative coefficients times probabilities of agreement along subsets of edges of the path \(0,\ldots,L\). A connected component of size \(m\) contributes \(\sum_l p_l^m\), independently across components. Each factor is minimized at \(\bar p\) by convexity. The entry is therefore at most one and at least its uniform value \(u_i^L\), since at \(\bar p\) the constant unit vector is an eigenvector with eigenvalue \(u_i\) in that coordinate. All residual squares are simultaneously largest there. This proves (15). The argument asserts uniform-point maximality only for the constructed matrices.

## 7. Evaluation and depth thresholds

Write \(u=J_k^{-1}(r)\), \(h=h_{k,L}\). From the formula for \(J_k\),
\[
 J_k'(u)=\frac{ku-1}{2(k-1)u(1-u)},\qquad
 -h'(r)=4L(k-1)\frac{u^L(1-u)(1-u^L)}{ku-1}.
\]
In particular \(J_k\) increases continuously from zero to infinity, and \(h\) decreases strictly, with derivative limits \(-\infty\) and \(0\) at zero and infinity. On \(1/k<u<1\), the sign of \(h''(r)\) is the sign of
\[
 D_{k,L}(u)=-u\frac{d}{du}\log(-h'(r))=
 \frac{u}{1-u}+\frac{ku}{ku-1}+\frac{Lu^L}{1-u^L}-L.
\]
This is strictly convex and tends to positive infinity at both ends. The first two terms are strictly convex and the third is convex by composition. For fixed \(u\) in the domain it decreases as either \(k\) or \(L\) increases. For \(L\) use that \(L/(e^{tL}-1)\) decreases for \(t=-\log u>0\), since \((e^x-1)/x\) increases on \(x>0\).

Here are exact rational sign certificates. In the first table the tangent
\(B(z)=D_{k,L}(v)+(z-v)D_{k,L}'(v)\) satisfies both \(B(1/k)>1/200\) and \(B(1)>1/200\). In the second, \(D_{k,L}(v)<-1/100\).
\[
\begin{array}{c|rrrr}
 (k,L)&(2,6)&(3,4)&(4,3)&(11,2)\\ \hline
 v&11/16&6/11&5/11&4/15
\end{array}
\qquad
\begin{array}{c|rrrrr}
 (k,L)&(2,7)&(3,5)&(4,4)&(5,3)&(12,2)\\ \hline
 v&2/3&1/2&1/2&2/5&1/4
\end{array}
\]
These inequalities follow by direct substitution with
\[
 D_{k,L}'(v)=(1-v)^{-2}-k(kv-1)^{-2}
 +L^2v^{L-1}(1-v^L)^{-2}.
\]
The positive tangents bound \(D\) below on each entire interval. Decreasing \(k\) restricts the domain, while increasing \(k\) preserves any negative witness. Monotonicity in both parameters thus gives exactly the threshold table in the statement.

Below threshold, \(h\) is convex including at zero by continuity and Jensen with monotonicity gives \(C_{k,L}=h\). At and above threshold, \(D\) has exactly two zeros, so in the rate variable there are \(0<\alpha<\beta\) such that \(h'\) strictly increases, decreases, then increases on the three successive intervals. For any slope \(v\in(h'(\beta),h'(\alpha))\), write \(\ell<m<z\) for the three roots of \(h'=v\). The signed area
\[
 A(v)=h(z)-h(\ell)-v(z-\ell)=\int_\ell^z(h'(r)-v)\,dr
\]
has derivative \(\ell-z<0\) by differentiation of the outer inverse branches, where \(h''>0\). At the lower slope limit \(m,z\) merge at \(\beta\) and the limiting integral is positive. At the upper limit \(\ell,m\) merge at \(\alpha\) and it is negative. These limits follow by continuity of the inverse branches and the strict sign between adjacent roots. Thus there is a unique zero. No adjacent pair or pair at a boundary slope works since the integrand has one strict sign between them. Outside the closed slope range there is at most one root.

For the outer pair at the zero, \(h(r)-vr\) first increases then decreases between them to its initial value. Hence the chord lies strictly below \(h\) inside. Replacing the arc by this chord makes a strictly decreasing convex function, since the slopes agree at each join. Jensen and monotonicity bound the cost of every allowed mixture below by this function at the budget. One mass off the chord and the two endpoint masses with the given mean on the chord attain it. This proves the asserted formula and strict decrease of \(C_{k,L}\) everywhere.

It follows that \(C_{k,L}(\rho)\le V_d\le C_{k,L}(\rho)+1/d\). In the two-rate case round the higher-rate mass down to a multiple of \(1/d\), using the lower rate for the rest. The mean stays feasible and the cost is in \([0,1]\). Equations (11)–(12) now prove both quantitative barrier claims on the joint matching event. Direct substitution gives the stated inverse at \(k=2\).

For fixed \(u\) with \(1/k\le u<1\), differentiating \(J_k(u)\) in real \(k\) gives \(\log(ku)/(2(k-1)^2)\). Thus increasing integer \(k\) strictly raises \(J_k(u)\) at every such \(u\), including the old left endpoint by integration. At every finite \(r\) the inverse strictly decreases and \(h_{k,L}(r)\) strictly increases. Using an attaining finite mixture for the larger \(k\) as a competitor for the smaller proves strict increase of \(C_{k,L}(\rho)\).

## 8. Why even three pairwise optima are incompatible

It suffices by (11)–(12) to show a uniform positive gap for the deterministic maximum at the three midpoints in the first three models. At each midpoint the two active blocks alone give precisely the two-model product. The corresponding principal submatrices satisfy the two-model budget. By (16) and the mixture definition, the midpoint loss for pair \(i,l\) is at least
\[
 C_{2,L}\left(\frac1L\sum_j I((S_j)_{\{i,l\}})\right)\ge C_{2,L}(\rho).
 \tag{17}
\]
If there were no positive gap eventually, there would be a sequence of dimensions tending to infinity and feasible tuples with all three losses tending to \(C_{2,L}(\rho)\). Strict decrease and continuity from Section 7, and the individual upper bounds \(\rho\), force every one of the three pair costs in every layer to converge to \(\rho\).

Fix a layer and denote its triple by
\[
 U=\begin{pmatrix} I&A&B\\ A^{\mathsf T}&I&C\\ B^{\mathsf T}&C^{\mathsf T}&I\end{pmatrix}.
\]
All off-diagonal blocks are strict contractions by positive definiteness. Taking a Schur complement of the first block gives diagonal blocks \(D=I-A^{\mathsf T}A,\ E=I-B^{\mathsf T}B\), with cross block \(C-A^{\mathsf T}B\). Put \(Z=D^{-1/2}(C-A^{\mathsf T}B)E^{-1/2}\). The remaining determinant after factoring out \(\det D\det E\) is \(\det(I-Z^{\mathsf T}Z)\), with \(I-Z^{\mathsf T}Z\succ0\). Therefore
\[
 2\rho-I(U_{\{1,2\}})-I(U_{\{1,3\}})
 \ge I(U)-I(U_{\{1,2\}})-I(U_{\{1,3\}})
 \ge \frac{\|C-A^{\mathsf T}B\|_F^2}{2d}.
\]
Here \(-\log(1-x)\ge x\) bounds the cost from below by \(\|Z\|_F^2/(2d)\), and \(D,E\preceq I\). Thus \(C-A^{\mathsf T}B=o(\sqrt d)\) in Frobenius norm. The same reasoning centered at the second block gives \(B-AC=o(\sqrt d)\). Hence \((I-AA^{\mathsf T})B=o(\sqrt d)\) in that norm.

For \(0<\delta<1\), the proportion of eigenvalues of \(I-AA^{\mathsf T}\) below \(\delta\) is at most \(2\rho/\log(1/\delta)\) by the pair determinant constraint. On their eigenspace the squared Frobenius norm of the projected \(B\) is at most the dimension, since \(B\) is a contraction. On the complementary space it is at most \(\delta^{-2}\|(I-AA^{\mathsf T})B\|_F^2\). First sending \(d\) to infinity then \(\delta\) to zero proves \(\|B\|_F/\sqrt d\to0\).

This holds in every layer for pair \(1,3\). Telescoping its midpoint product against the tuple with zero cross blocks changes the product by \(o(\sqrt d)\) in Frobenius norm, since the layer differences have norms \(\|B\|_F/\sqrt2\) in Frobenius norm and all remaining factors are contractions. Its loss therefore tends to \((1-2^{-L})^2=C_{2,L}(0)>C_{2,L}(\rho)\), a contradiction. This proves an eventual deterministic positive gap. Decreasing it by a factor of two absorbs the uniform error from (11)–(12) for sufficiently large \(d\). All conclusions hold on the single event established in Section 3. \(\square\)
