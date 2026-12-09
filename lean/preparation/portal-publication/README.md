# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    C*-Algebraic Dubinin–Sugawa Dual Mean Value Conjecture

## Original statement

    Let $A$ be a commutative complex $C^*$-algebra, let $n\ge 2$, and let $a_1,\ldots,a_n\in A$. Set $P(t)=\prod_{i=1}^{n}(t-a_i)$ for $t\in A$. For every $z\in A$ with $P'(z)\ne 0$, does there exist $w\in A$ with $P'(w)=0$ such that
    
    $$
    \frac{\lVert P'(z)\rVert}{n}\le \frac{\lVert P(z)-P(w)\rVert}{\lVert z-w\rVert}.
    $$

## Source or original work

    K. Mahesh Krishna, C*-Algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture, arXiv:2206.08154v1 (2022). Section 3, p. 7, Conjecture 3.1. Section 2, pp. 4–5, defines the derivative and the criticality convention. Theorem 3.3 proves the quadratic case.

## Definitions and assumptions

    The derivative is the sum of the products obtained by omitting one factor at a time.
    
    $$
    P'(t)=\sum_{j=1}^{n}\prod_{\substack{1\le i\le n\\i\ne j}}(t-a_i)
    $$
    
    Roots may repeat. Both products have at least one factor on the stated domain, so the formula also applies when $A$ has no unit. All norms are those of $A$. The criticality conditions imply $z\ne w$, so $\lVert z-w\rVert>0$. Lean quantifies over carriers in $\mathrm{Type}\,0$.
