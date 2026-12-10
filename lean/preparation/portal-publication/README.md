# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Olairez Question 6.2 on the affine symmetries of the dihedral permutohedron

## Original statement

    For every integer $n\ge 3$, let $\rho=(1,2,\ldots,n)$ and let $D_{2n}$ act on $\mathbb{R}^n$ by the permutation matrices in Equation (2) of Olairez's paper. Put
    $$
    Q_n=\operatorname{conv}(D_{2n}\rho),\qquad
    c=\frac{n+1}{2}(1,\ldots,1).
    $$
    Write $[k]_n$ for the representative of $k$ modulo $n$ in $\{1,\ldots,n\}$, and define the paper's rotation and reflection vertices by
    $$
    (r_j)_i=[i+j-1]_n,\qquad f_j=2c-r_j
    \quad (1\le i,j\le n).
    $$
    Determine the full group $G_n$ of real affine bijections of the affine span of $Q_n$ that carry $Q_n$ onto itself, with composition as the group operation.
    
    Show that $\operatorname{aff}(Q_n)=H_n$, where
    $$
    H_n=\left\{x\in\mathbb{R}^n:\sum_{i=1}^n x_i=\frac{n(n+1)}2\right\},
    $$
    and that the following classification holds. There is a group isomorphism
    $$
    S_n\times\{1,-1\}\;\cong\; G_n
    $$
    sending $(\sigma,\varepsilon)$ to the affine symmetry $T_{\sigma,\varepsilon}$ given on the two vertex families by
    $$
    \begin{aligned}
    T_{\sigma,\varepsilon}(r_j)&=c+\varepsilon(r_{\sigma(j)}-c),\\
    T_{\sigma,\varepsilon}(f_j)&=c+\varepsilon(f_{\sigma(j)}-c).
    \end{aligned}
    $$
    Here $\{1,-1\}$ has multiplication as its group operation. Every symmetry fixes $c$, the element $(\mathrm{id},-1)$ acts by $x\mapsto 2c-x$, and $|G_n|=2n!$.

## Source or original work

    Colin Olairez, Triangulation, Volume, and Symmetries of a Dihedral Group Analogue of the Permutohedron, arXiv:2610.28672v2 (30 October 2026). DOI 10.48550/arXiv.2610.28672. §6, Question 6.2, printed and PDF p. 21.

## Definitions and assumptions

    The dimension parameter is a natural number $n\ge 3$, including both even and odd values. In the residue indexing with $0$ representing the paper's label $n$, the two generators are the permutations $i\mapsto 3-i$ and $i\mapsto 2-i$ modulo $n$. The matrix action is $(g x)_i=x_{g^{-1}(i)}$. The basepoint has exactly the coordinates $1,2,\ldots,n$. The affine symmetry group is taken over the real numbers on the intrinsic affine span, with no lattice-preservation condition.
