# Černý selection-rule companion

RIME Paper XXVI, version 2.0. This note accompanies Appendix A.

This note retains the parity-resolved Perron-row calculation that is no longer
needed for the second-order coefficients of Theorem A.1. The manuscript proof
uses the coarser estimate
\[
v^TG^{-1}v\le n^2\theta^2\le3\qquad(n\ge64).
\]
The sums below give a stronger coupling bound and explicit constants.

The notation is that of Appendix A. In particular
\(L=2n-1\), \(\theta=\pi/L\), \(g_k=\rho_0-\lambda_k\),
\(G=\operatorname{diag}(g_k)_{k\ge2}\), and
\(v_k=\widetilde D_{1k}\).

## Selection rule

For \(2\le k\le n-1\),

$$
\widetilde D_{1k}=(-1)^k\frac{4\sin\theta}{2n-1}
\frac{\sin(k\theta)}
{\cos\theta-(-1)^k\cos(k\theta)}.
$$

By the finite sine orthogonality identity in Lemma 4.4, the unnormalized
vectors satisfy \(\|u_k\|^2=(2n-1)/4\). Evaluating \(u_1^TDu_k\) with the
finite Dirichlet sine sum gives the displayed identity.

For even \(k\),

$$
|\widetilde D_{1k}|\le\frac{8\pi^2}{3(2n-1)k},
\qquad g_k=\cos\theta+\cos(k\theta)\ge\frac12.
$$

For odd \(k\ge3\),

$$
|\widetilde D_{1k}|\le\frac{8\pi^2k}{(2n-1)^3},
\qquad
g_k=\cos\theta-\cos(k\theta)
\ge\frac{16k^2\theta^2}{9\pi^2}.
$$

These estimates use the elementary bounds
\(2x/\pi\le\sin x\le x\) on \([0,\pi/2]\).

## Coupling sums

Squaring the preceding estimates and dividing by the gap once or twice gives

$$
\begin{array}{c|cc}
 & |v_k|^2/g_k & |v_k|^2/g_k^2\\ \hline
k\text{ even} & 128\pi^4/(9L^2k^2) & 256\pi^4/(9L^2k^2)\\
k\ge3\text{ odd} & 36\pi^4/L^4 & 81\pi^4/(4L^2k^2).
\end{array}
$$

Each table entry is an upper bound. Use
\(\sum_{k\ge2,\ k\ {\rm even}}k^{-2}=\pi^2/24\),
\(\sum_{k\ge3,\ k\ {\rm odd}}k^{-2}\le\pi^2/8\), and the loose bound
\(L/2\) for the number of odd modes. Adding the two rows gives

$$
\begin{aligned}
v^TG^{-1}v
&\le \frac{16\pi^6}{27(2n-1)^2}
+\frac{18\pi^4}{(2n-1)^3},\\
v^TG^{-2}v
&\le \frac{1}{(2n-1)^2}
\left(\frac{32\pi^6}{27}+\frac{81\pi^6}{32}\right).
\end{aligned}
$$

For the rounded constants, \(\pi^2<10\) and \(n/L\le64/127\) give

$$
\begin{aligned}
n^2v^TG^{-1}v
&\le\left(\frac{64}{127}\right)^2
\left(\frac{16000}{27}+\frac{1800}{127}\right)<155,\\
n^2v^TG^{-2}v
&\le\left(\frac{64}{127}\right)^2
\left(\frac{32000}{27}+\frac{81000}{32}\right)<944.
\end{aligned}
$$

In particular, uniformly for \(n\ge64\),

$$
v^TG^{-1}v\le200n^{-2},\qquad
v^TG^{-2}v\le1000n^{-2}.
$$

These bounds control \(v^TG^{-2}v\) as well as \(v^TG^{-1}v\). The manuscript
second-order argument needs only the coarser \(O(1)\) estimate for
\(v^TG^{-1}v\).
