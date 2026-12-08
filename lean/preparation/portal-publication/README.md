# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asgarli–Ghioca’s characteristic-zero analogue for colliding orbits (Remark 2.8)

## Original statement

    Let $L$ be any field of characteristic zero and fix an algebraic closure $\overline L$. Take an integer $d\ge 2$ and polynomials $c_0,\ldots,c_{d-2},\alpha_1,\alpha_2,\beta\in L[z]$. For each $\lambda\in\overline L$ define the polynomial in normal form
    
    $$f_\lambda(x)=x^d+\sum_{i=0}^{d-2}c_i(\lambda)x^i.$$
    
    Write $f^{\circ n}$ for the $n$th compositional iterate and take $f^{\circ 0}=\mathrm{id}$. Define the set of common-target parameters by
    
    $$C(\alpha_1,\alpha_2;\beta)=\{\lambda\in\overline L:\exists m,n\ge 1,\ f_\lambda^{\circ m}(\alpha_1(\lambda))=f_\lambda^{\circ n}(\alpha_2(\lambda))=\beta(\lambda)\}.$$
    
    Does infinitude of $C(\alpha_1,\alpha_2;\beta)$ imply that at least one of the following conditions holds?
    
    **(1)** There exist a polynomial family $g_\lambda(x)$ with coefficients polynomial in $\lambda$ over $L$ and fixed integers $k>0$ and $m,n\ge 0$. The family may be unnormalized. For all $\lambda\in\overline L$,
    
    $$f_\lambda^{\circ k}\circ g_\lambda=g_\lambda\circ f_\lambda^{\circ k}$$
    
    and
    
    $$f_\lambda^{\circ m}(\alpha_1(\lambda))=g_\lambda(f_\lambda^{\circ n}(\alpha_2(\lambda)))\quad\text{or}\quad f_\lambda^{\circ m}(\alpha_2(\lambda))=g_\lambda(f_\lambda^{\circ n}(\alpha_1(\lambda))).$$
    
    **(2)** There exist a fixed positive integer $k$ and a fixed index $j\in\{1,2\}$ such that
    
    $$f_\lambda^{\circ k}(\alpha_j(\lambda))=\beta(\lambda)\qquad(\lambda\in\overline L).$$

## Source or original work

    Shamil Asgarli, Dragos Ghioca, Collision of orbits for families of polynomials defined over fields of positive characteristic, arXiv:2508.06279v2 (1 April 2026). §2.3, Remark 2.8, pp. 7–8. The family and conclusions (1)–(2) are in Conjecture 2.6, eqs. (2.3.1)–(2.3.2), p. 6. Positive compositional iterate times are defined in §1.1, p. 1. The remark first appeared in arXiv v1 (8 August 2025). The journal version is Math. Z. 313(2), article 29 (2026), DOI 10.1007/s00209-026-04043-2.

## Definitions and assumptions

    The base field $L$ has characteristic zero. The parameters range over $\overline L$, and the coefficient and marked polynomials are defined over $L$. The family is monic of fixed degree $d\ge 2$ with zero $x^{d-1}$ coefficient. The times $m,n\ge 1$ in the parameter set are independent and may vary with $\lambda$.
