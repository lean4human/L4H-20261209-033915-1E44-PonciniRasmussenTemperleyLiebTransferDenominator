# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Poncini–Rasmussen Conjecture 4.20 on the Temperley–Lieb transfer denominator

## Original statement

    Let \(n\ge3\), let \(\beta\) be an indeterminate, and work in the Temperley–Lieb algebra \(TL_n(\beta)\) over \(K=\mathbb C(\beta)\). Write \(T_n(u,\beta)\) for the double-row transfer operator (4.27) and \(h=h_{-2/\beta}\) for the principal Hamiltonian with normalization (4.74). Let \(d\) be the degree of the minimal polynomial of \(h\) over \(K\).
    
    The second branch of (4.87) specifies a monic reduced common denominator \(f_n\) by the identity
    \[
    T_n(u,\beta)=\bigl(\beta[n+1]_{u^2}+2u[n]_{u^2}\bigr)1_n+
    \frac{u(\beta+2u)(2+\beta u)}{f_n(\beta)}
    \sum_{i=1}^{d-1}a_i(u,\beta)h^i.
    \]
    Here \([m]_z=\sum_{j=0}^{m-1}z^j\), each \(a_i\) lies in \(\mathbb C[\beta,u]\), and for every complex root \(b\) of \(f_n\) at least one \(a_i(u,b)\) is a nonzero polynomial in \(u\).
    
    Conjecture 4.20 predicts that this denominator exists for every \(n\ge3\) and has the following factorization with \(p_n\) even and without repeated complex roots.
    \[
    f_n(\beta)=(\beta^{2n}-4^n)^{n-2}p_n(\beta).
    \]

## Source or original work

    Xavier Poncini and Jørgen Rasmussen, Integrability of planar-algebraic models, arXiv:2206.14462v2 (2023), J. Stat. Mech. (2023) 073101, DOI 10.1088/1742-5468/acdce7. Conjecture 4.20, equation (4.93), p. 33.

## Definitions and assumptions

    Use \(R(u)=1+ue\) with identity boundary elements as in (4.25). Write \(Q_n(u,\beta)\) for the sum \(\sum_{j=0}^{n-2}\sum_{k=0}^{n-2-j}u^{2k}S^{(n)}_{j,k}(u,\beta)\) in (4.45). The normalization of the Hamiltonian is \(h=(-2/\beta)^{-(n-2)}Q_n(-2/\beta,\beta)\). In (4.93), “non-degenerate” is read as squarefree over \(\mathbb C\).
