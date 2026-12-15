# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum size of projective h-Sidon sets over finite fields

## Original statement

    For $W\subseteq K$, let $\mathcal B(W,h)$ be the set of distinct endpoint unions obtained by choosing $h+1$ distinct unordered non-diagonal solution pairs in $W$ for a single normalized representative. Prove that every such union has size $2(h+1)$. Show that a set $A\subseteq W$ is projective $h$-Sidon exactly when it contains no member of $\mathcal B(W,h)$.
    
    For a nonnegative integer $k$ and a subfamily $J\subseteq\mathcal B(W,h)$, put $U_J=\bigcup_{E\in J}E$, with $U_\varnothing=\varnothing$. Prove that the number of projective $h$-Sidon $k$-subsets of $W$ equals the integer
    $$
    C_{W,h}(k)=\sum_{J\subseteq\mathcal B(W,h)}(-1)^{|J|}\binom{|W|-|U_J|}{k-|U_J|}.
    $$
    The summand is zero if $k<|U_J|$ or $k>|W|$.
    
    Let $m$ be the largest integer $0\le k\le q$ with $C_{K,h}(k)>0$. Prove that $C_{K,h}(m)>0$, that some projective $h$-Sidon set has size $m$, that every projective $h$-Sidon subset of $K$ has size at most $m$, and that $m$ depends only on $q$ and $h$.
    
    For $W\subseteq K$ and any nonnegative integer $k$, show that if $C_{W,h}(k)>0$ and $k<|W|$, then some $x\in W$ satisfies $C_{W\setminus\{x\},h}(k)>0$. Show that if $C_{W,h}(k)>0$ and $|W|=k$, then $W$ is projective $h$-Sidon. Starting from $W=K$ with $k=m$, the repeated deletions therefore recover an attaining set.

## Source or original work

    Zoltán Lóránt Nagy and Zsuzsa Weiner, Extremal secant size distributions in projective planes, arXiv:2610.28541v1, 20 October 2026, §6, Problem 6.4 (Projective Sidon sets).

## Definitions and assumptions

    Let $q$ be any prime power, $K$ a finite field of order $q$, and $h\ge1$ an integer. A set $A\subseteq K$ is projective $h$-Sidon if, for every $[a:b:c]\in\mathrm{PG}(2,q)$ with $b^2-ac\ne0$, at most $h$ unordered pairs of distinct elements $u,v\in A$ satisfy $auv+b(u+v)+c=0$. Multiplying the coefficients by a nonzero scalar preserves both admissibility and the solution pairs. The normalized representatives are $(1,b,c)$ for $b,c\in K$ with $b^2\ne c$, and $(0,1,c)$ for $c\in K$. This includes characteristic two.
