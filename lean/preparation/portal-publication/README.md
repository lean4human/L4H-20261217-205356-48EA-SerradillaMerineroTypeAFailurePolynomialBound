# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Polynomial bound for type (A) failures of the k-gap swap

## Original statement

    For each integer $k\ge 4$ and every genus $g\ge 0$, prove that the number $a_k(g)$ of type (A) failures on the natural domain satisfies
    $$
    a_k(g)\le 2g\sum_{j=0}^{k-2}\binom{2g}{j}2^j.
    $$
    In particular, the count is bounded above by a polynomial in $g$ for each fixed $k$.

## Source or original work

    José Miguel Serradilla-Merinero, Beyond quasi-ordinarization: swapping the multiplicity for a large gap, arXiv:2612.26281v1, 16 December 2026. Section 8, Question 8.2, second clause, page 18. Proposition 3.3 defines type A. Remark 7.3 gives a linear upper bound for the third-gap swap.

## Definitions and assumptions

    A numerical semigroup $S$ is an additive submonoid of $\mathbb N_0$ with finite complement. Its genus $g$ is its number of gaps and its multiplicity $m$ is its least positive element. Write its gaps in decreasing order as $F=F_1>F_2>\cdots>F_g$. For $1\le k\le g$, set $A_k=\{F_1,\ldots,F_{k-1}\}$ and $T_k(S)=(S\setminus\{m\})\cup\{F_k\}$. The natural domain requires $m\le g-k+1$, equivalently $F_k>m$. A type (A) failure means $2F_k\in A_k$. Each semigroup satisfying this condition is counted once, even if it also has a type (B) failure. An empty family has count zero. Use $\binom{n}{j}=0$ for $j>n$.
