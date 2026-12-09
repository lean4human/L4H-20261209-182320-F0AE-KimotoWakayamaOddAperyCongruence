# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimoto–Wakayama Conjecture 3.6 on odd-weight normalized Apéry-like congruences (odd primes)

## Original statement

    For every odd prime $p$ and positive integers $m,n,s$ with $s\le mp$ and $s\le mp^{n-1}$, write $A_s(j)=\widetilde J_{2s+1}(j)$ for the normalized odd-weight Apéry-like numbers. Does the common denominator $p^{2s+1}A_s(mp)$ differ from zero, with the two ratios congruent modulo $p^n$ and the right-hand ratio nonzero modulo $p^n$?
    
    $$
    \frac{p^{(2s+1)n}A_s(mp^n)}{p^{2s+1}A_s(mp)}
    \equiv \frac{p^{(2s+1)(n-1)}A_s(mp^{n-1})}{p^{2s+1}A_s(mp)}
    \not\equiv 0 \pmod{p^n}.
    $$

## Source or original work

    Kazufumi Kimoto and Masato Wakayama, “Apéry-like numbers for non-commutative harmonic oscillators and automorphic integrals”, arXiv:1905.01775v2 (2019). §3.5, p. 25, Conjecture 3.6, first displayed congruence. The normalization, recurrence, and initial values are in §3.4, pp. 22–23.

## Definitions and assumptions

    For $s,j\in\mathbb{Z}_{\ge 0}$, define $A_s(j)\in\mathbb{Q}$ by the following initial values and recurrences. Set $A_0(0)=1$ and $A_0(j)=\frac{2j}{2j+1}A_0(j-1)$ for $j\ge 1$. For $s\ge 1$, set $A_s(0)=0$, $A_1(1)=1$, and $A_s(1)=0$ for $s\ge 2$. For $s\ge 1$ and $j\ge 2$, use (3.22).
    
    $$
    4j^2 A_s(j) - (8j^2-8j+3)A_s(j-1) + 4(j-1)^2 A_s(j-2) = 4A_{s-1}(j-1).
    $$
    
    For $x,y\in\mathbb{Q}$, $x\equiv y\pmod{p^n}$ means there are $a,b\in\mathbb{Z}$ with $p\nmid b$ and $b(x-y)=p^n a$.
