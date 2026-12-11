# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Free energy equality for a hyperbolic space times a circle and a sphere

## Original statement

    Consider a conformally coupled free scalar on $H^{p+1}\times S^1$ with Dirichlet boundary conditions on the hyperbolic factor, and on the round sphere $S^{p+2}$. Use the zeta regularization specified below. Prove that for every positive odd integer $p$ the renormalized free energies agree.
    
    $$
    F_{\mathrm{ren}}\bigl[H^{p+1}\times S^1\bigr]
    =F_{\mathrm{ren}}\bigl[S^{p+2}\bigr].
    $$

## Source or original work

    Tatsuma Nishioka and Yoshiki Sato. Free energy and defect C-theorem in free scalar theory. Journal of High Energy Physics, May 2021, article seventy-four. End of section four dot two dot two, on printed page thirty-two, at equation four dot fifty-two and the paragraph immediately following it. The two explicit free energies are given in equations four dot fifty-one and three dot nineteen.

## Definitions and assumptions

    Write $p=2r+1$ with $r\in\mathbb N$ and $r\ge 0$. The hyperbolic space and the circle use the same radius. The source's zeta prescription gives only finite terms in these odd total dimensions, so there is no radius or cutoff parameter in the formulas. Let $\zeta$ be the Riemann zeta function, and define the signed sphere coefficients $a_n$ and the hyperbolic coefficients $b_k$ by
    
    $$
    \begin{aligned}
    A_r(x)&=\prod_{j=0}^{r}(x-j^2), & a_n&=[x^n]A_r(x),\\
    B_r(x)&=\prod_{j=0}^{r-1}\bigl(x+(j+\tfrac12)^2\bigr), & b_k&=[x^k]B_r(x).
    \end{aligned}
    $$
    
    Use the following constants and rising factorial. Empty sums are zero and empty products are one. Here $\log$ denotes the natural logarithm.
    
    $$
    c=\frac{(-1)^{r+1}}{(2r+1)!},\qquad E_t=1-2^{-2t},\qquad
    (u)_v=\prod_{j=0}^{v-1}(u+j),\qquad
    G_r=(\tfrac12-r)_{2r+1}.
    $$
    
    The product-space free energy in the source's zeta prescription is
    
    $$
    \begin{aligned}
    F_{\mathrm{ren}}\bigl[H^{2r+2}\times S^1\bigr]
    ={}&-2c\sum_{k=0}^{r}\frac{b_k(2k+1)!}{(2\pi)^{2k+2}}
    \Biggl[\sum_{m=1}^{k} E_{k+1-m}\,\zeta(2m)\,\zeta(2k+3-2m)\\
    &\hspace{2.5em}-\frac{E_{k+1}}{2}\,\zeta(2k+3)
    +2E_{k+1}\,\zeta(2k+2)\log 2\Biggr].
    \end{aligned}
    $$
    
    The sphere free energy in the same prescription is
    
    $$
    \begin{aligned}
    F_{\mathrm{ren}}\bigl[S^{2r+3}\bigr]
    ={}&\frac{G_r}{2(2r+2)!}\log 2\\
    &+\sum_{k=1}^{r+1}
    \left(\sum_{n=k}^{r+1}
    \frac{(-1)^{k+1}a_n(1-2^{2k})(2n-2k+1)_{2k}}
         {2^{2k+2n}\pi^{2k}(2r+2)!}\right)\zeta(2k+1).
    \end{aligned}
    $$
