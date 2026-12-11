# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shannon's circle-vertex formula and the 3-, 4-, 5-seed growth counts

## Original statement

    Circle process: for distinct points $a\ne b$ in the plane $\mathbb C$, let $R=|a-b|$, $V_0=\{a,b\}$, $V_{n+1}=V_n\cup\{p:|p-u|=|p-v|=R \text{ for distinct } u,v\in V_n\}$, and $a(n)=|V_n|$. Lattice growth: on $\mathbb Z^2$ (axial coordinates) with directions $D=\{(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)\}$, let $S_m(0)=\{(j,0):0\le j<m\}$ and let $S_m(n+1)$ be $S_m(n)$ together with every site having at least two distinct neighbors $p+d$ ($d\in D$) in $S_m(n)$; put $s_m(n)=|S_m(n)|$. Let $(c_0,c_1,c_2)=(0,4,2)$. Then for all distinct $a,b$: $a(n)=s_2(n)$ for all $n\ge0$; for $n\ge1$, $a(n)=(3n^2+5n+c_{n\bmod 3})/3$. For all $n\ge0$: $s_3(n)=n^2+3n+1$ if $n>0$ and $3\mid n$, and $s_3(n)=n^2+3n+3$ otherwise; $s_4(n)=(3n^2+13n+12+2(n\bmod 3))/3$. Finally $s_5(0)=5$, $s_5(1)=13$, and for $n\ge2$, $s_5(n)=(3n^2+17n+25-2((n-1)\bmod 3))/3=a(n)+4n+7$. (The Shannon formula is not claimed at $n=0$, where $a(0)=2$.)

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    $a\ne b$ only (any pair of distinct starting points).
