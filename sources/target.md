# The sharp loss barrier for averaging any fixed number of matched random linear networks

Fix integers \(k\ge2\) and \(L\ge2\), and real numbers \(a,\rho>0\).
For each integer \(d\ge2\), let
\[
 c=\lceil e^{\rho d}\rceil,\qquad n=cd,\qquad
 g=(c/(c+a))^L .
\]
For each model \(i\in[k]=\{1,\ldots,k\}\) and layer \(1\le j\le L\),
let \(F_j^i\in\mathbb R^{n\times d}\) be a vertical stack of \(c\)
Haar-uniform real orthogonal \(d\times d\) matrices. All \(kLc\) blocks are independent.

The real bias-free linear networks have input and output dimension \(d\) and \(L\) hidden layers of width \(n\). For a tuple of frames \(H=(H_1,\ldots,H_L)\) of the indicated sizes set
\[
 W_1(H)=H_1,\qquad W_j(H)=H_jH_{j-1}^{\mathsf T}/c\quad(2\le j\le L),
 \qquad W_{L+1}(H)=g H_L^{\mathsf T}/c .
\]
For a weight tuple \(W\), set
\[
 R(W)=\mathbb E_D\|W_{L+1}D_L W_L\cdots D_1W_1-I_d\|_F^2 ,
 \qquad \|X\|_F^2=\operatorname{tr}(X^{\mathsf T}X).
\]
The masks \(D_j\) are diagonal of size \(n\), with all diagonal entries independent of each other and of the frames, taking value \(1+a\) with probability \(1/(1+a)\) and zero otherwise.

Use either class \(\star=+\) of ordinary permutation matrices of size \(n\), or \(\star=\pm\) of signed permutation matrices (one nonzero entry per row and column, equal to \(1\) or \(-1\)). Choose \(P_j^i\) in this class with \(P_j^1=I_n\), and put \(H_j^i=P_j^i F_j^i\). For
\(p\in\Pi_k=\{p\in[0,1]^k:\sum_i p_i=1\}\) put
\[
 E(P,p)=\frac{R(\sum_i p_i W(H^i))-d(1-g)}d,
 \qquad
 \Delta_{d,k}^{\star}=\min_P\max_{p\in\Pi_k} E(P,p).
\]
The average is taken separately at each weight matrix using the same \(p\). Each vertex network has unmasked product \(gI_d\) and loss \(d(1-g)\).
Define \(\Gamma_{d,k}^{\star}\) by the same minimum and maximum with \(p\) restricted to have at most two nonzero entries. A single choice of all permutations is used throughout the maximum in either problem.

Use natural logarithms. Define the increasing bijection \(J_k:[1/k,1)\to[0,\infty)\) and the cost functions
\[
 J_k(u)=-\frac{\log(ku)+(k-1)\log\big(k(1-u)/(k-1)\big)}{2(k-1)},
 \quad h_{k,L}(r)=\big[1-(J_k^{-1}(r))^L\big]^2 ,
\]
\[
 C_{k,L}(x)=\inf\left\{\sum_{i=1}^m\theta_i h_{k,L}(r_i):
 m\in\mathbb Z_{\ge1},\quad \theta_i,r_i\ge0,\quad
 \sum_i\theta_i=1,\quad \sum_i\theta_i r_i\le x\right\}\quad (x\ge0).
\]

## Theorem

There are constants \(K<\infty\) and \(d_0\) depending only on \(k,L,a,\rho\) such that for every \(d\ge d_0\), with probability at least \(1-e^{-d^3}\) over the frames, both classes simultaneously satisfy
\[
 \left|\Delta_{d,k}^{\star}-C_{k,L}(\rho)\right|
 \le K\sqrt{\log d/d}.
\]
The same estimate holds if the maximum uses only \(p=(1/k,\ldots,1/k)\).
In particular the limit in probability for two models is \(C_{2,L}(\rho)\), with
\(J_2^{-1}(r)=(1+\sqrt{1-e^{-2r}})/2\).
For fixed \(L,\rho\) the limit is strictly increasing in \(k\).

**When unequal allocations help.** Define the threshold depth by
\[
\begin{array}{c|ccccc}
 k&2&3&4&5\text{ through }11&12\text{ or more}\\ \hline
 L_*(k)&7&5&4&3&2
\end{array}
\]
For \(L<L_*(k)\), \(C_{k,L}=h_{k,L}\) everywhere. For \(L\ge L_*(k)\), writing \(h=h_{k,L}\), there is a unique pair \(0<r_-<r_+<\infty\) such that
\[
 h'(r_-)=h'(r_+)=\frac{h(r_+)-h(r_-)}{r_+-r_-}.
\]
On \((r_-,r_+)\), \(C_{k,L}\) equals the chord joining the indicated points and is strictly below \(h\). Elsewhere it equals \(h\).

**Simultaneous pairwise interpolation.** For every \(k\ge3\) there is a constant \(\epsilon>0\) depending only on the fixed parameters such that, on the same event for all sufficiently large \(d\), both classes satisfy
\[
 \Gamma_{d,k}^{\star}\ge C_{2,L}(\rho)+\epsilon .
\]
This bound also holds when only the three pairwise midpoints among the first three networks are tested.

## Joint matching theorem

For layer \(j\) let \(\mathcal M_j^\star\) be the set, over the allowed permutations, of all real symmetric \(kd\times kd\) block matrices
\[
 S=\left[(H_j^i)^{\mathsf T} H_j^l/c\right]_{i,l=1}^k .
\]
For \(A\subseteq[k]\), write \(S_A\) for the principal submatrix on its blocks. Let
\[
 \mathcal S_{d,k}(\rho)=
 \left\{S=S^{\mathsf T}\succ0:\ S_{ii}=I_d\ (1\le i\le k),\qquad
 -\frac1{2d}\log\det S_A\le (|A|-1)\rho
 \quad\text{for every }A\subseteq[k],\ |A|\ge2\right\}.
\]
For nonempty matrix sets \(U,V\), define \(d_H(U,V)\) as the maximum of
\(\sup_{X\in U}\inf_{Y\in V}\|X-Y\|_{\rm op}\) and the same expression with \(U,V\) exchanged, using Euclidean operator norm.
With the same constants and on the same event,
\[
 \max_{j,\star} d_H(\mathcal M_j^\star,\mathcal S_{d,k}(\rho))
 \le K\sqrt{\log d/d}.
\]
