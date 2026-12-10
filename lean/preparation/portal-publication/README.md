# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Third-order Rényi equality for binary information combining with quantum side information

## Original statement

    Let $\rho_1=\rho_{X_1B_1}$ and $\rho_2=\rho_{X_2B_2}$ be independent classical–quantum inputs with uniform binary registers $X_1,X_2$. Let $Z=X_1\oplus X_2$ and let $\tau_{ZB_1B_2}$ be the marginal obtained by discarding $X_2$ after the classical CNOT $(X_1,X_2)\mapsto(Z,X_2)$. Write $H_i=\widetilde H_3^\downarrow(X_i\mid B_i)_{\rho_i}$ and $H_{\mathrm{out}}=\widetilde H_3^\downarrow(Z\mid B_1B_2)_\tau$. Prove that both implications hold.
    
    $$
    \begin{aligned}
    H_1+H_2\le \log 2 \quad&\Longrightarrow\quad
    H_{\mathrm{out}}=h_3\bigl(h_3^{-1}(H_1)\ast h_3^{-1}(H_2)\bigr),\\
    H_1+H_2\ge \log 2 \quad&\Longrightarrow\quad
    H_{\mathrm{out}}=H_1+H_2-\log 2+
    h_3\bigl(h_3^{-1}(\log 2-H_1)\ast h_3^{-1}(\log 2-H_2)\bigr).
    \end{aligned}
    $$

## Source or original work

    Christoph Hirche, Xinyue Guan, and Marco Tomamichel, Chain Rules for Rényi Information Combining, arXiv:2305.02589v1 (4 May 2023), DOI 10.1109/ISIT54713.2023.10206941. §V-B, Conjecture V.5, Eq. (V.15) and the sentence immediately after it, PDF p. 7. The order-three equality uses both entropy ranges. The remark after Proposition V.4 on the same page also anticipates an explicit equality at order three.

## Definitions and assumptions

    Each $B_i$ is an arbitrary finite-dimensional complex Hilbert space. For each $x\in\{0,1\}$, $\sigma_{i,x}$ is a positive semidefinite matrix of trace $1$ on $B_i$. The two input states and the output marginal are
    
    $$
    \rho_i=\tfrac12\sum_{x=0}^1 |x\rangle\langle x|\otimes \sigma_{i,x},
    \qquad
    \tau_{ZB_1B_2}
    =\tfrac14\sum_{x_1,x_2=0}^1 |x_1\oplus x_2\rangle\langle x_1\oplus x_2|
     \otimes \sigma_{1,x_1}\otimes \sigma_{2,x_2}.
    $$
    
    The sandwiched conditional Rényi entropy of order three is defined by
    
    $$
    \widetilde H_3^\downarrow(A\mid B)_\rho
    =-\tfrac12\log\operatorname{Tr}\bigl[(M\rho_{AB}M)^3\bigr],
    \qquad M=I_A\otimes \rho_B^{-1/3},\qquad
    \rho_B=\operatorname{Tr}_A\rho_{AB}.
    $$
    
    The inverse power is taken on the support of $\rho_B$ and set to zero on its kernel. All logarithms are natural. Set $h_3(p)=-\tfrac12\log(p^3+(1-p)^3)$ and $p\ast q=p(1-q)+(1-p)q$. The inverse $h_3^{-1}$ is the inverse of $h_3$ restricted to $[0,\tfrac12]$, with domain $[0,\log 2]$. Both implications apply at $H_1+H_2=\log 2$.
