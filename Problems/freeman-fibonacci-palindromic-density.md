---
slug: freeman-fibonacci-palindromic-density
bibkey: freeman2017generalized
doi: 10.1216/RMJ-2018-48-1-219
url: https://arxiv.org/abs/1604.06755v2
triage: theorem
motivation_gids:
  - D5/S1/Words/Palindromes/GoldenPalindromicPrefixComplete.goldenWord_palindromic_prefix_iff
  - D5/S1/Depth/ContinuedFractions/FreemanPalindromicDensityRefutation.density
---

# Freeman's Fibonacci palindromic density

## Problem

The second sentence of Conjecture 7.1 in David M. Freeman's *Generalized Palindromic Continued Fractions*, arXiv:1604.06755v2, p. 10, states

> Furthermore, for $r,s\in\mathbb{N}$ with $r\not=s$, we have $d_m([F(m,r,s)])=1/\varphi$.

For positive integers $m,r,s$ with $r\ne s$, form $F(m,r,s)$ from the Fibonacci word beginning $abaab$ by replacing $a$ with $(mr,r)$ and $b$ with $(ms,s)$. A positive prefix length qualifies when its digit word $U$ satisfies $[U]=m[\widetilde U]$, with $\widetilde U$ the reversal of $U$. If $L_j$ is the zero-based increasing enumeration of all qualifying lengths, then Section 6 defines $d_m$ as $\limsup_{j\to\infty}L_j/L_{j+1}$, with division in $\mathbb R$. Here $\varphi=(1+\sqrt5)/2$. [Freeman source note](../Library/Asymptotics/freeman2017generalized.md)

## Motivation

The Fibonacci family gives a concrete proposed value for Freeman's density. Its equality is the second sentence of Conjecture 7.1 and has its own preregistration. [#44181](https://github.com/the-omega-institute/trureturing/issues/44181)

## Gap

Fibonacci-core prefixes provide an infinite family of qualifying lengths. Evaluating the density requires the complete list, since any additional qualifying lengths can change which ratios are consecutive. The proof needs the converse for full blocks and a separate check of prefixes ending halfway through a block.

## Route

For a finite positive word $U$, write its continued-fraction matrix as $\begin{pmatrix}p&q\\u&v\end{pmatrix}$. The finite evaluator gives the criterion $[U]=m[\widetilde U]$ exactly when $q=mu$. Each block $(mt,t)$ has matrix $\begin{pmatrix}mt^2+1&mt\\t&1\end{pmatrix}$ and is fixed by weighted transposition. Weighted transposition reverses the order of the blocks, so matrix injectivity identifies qualifying full-block prefixes with palindromes of block labels. The assumption $r\ne s$ recovers the two Fibonacci letters from those labels. The frozen golden-prefix theorem classifies the ordinary palindromic block counts as $F_{Q+2}-2$ for $Q\ge1$, where $F_0=0$ and $F_1=1$. The term $Q=1$ gives the empty prefix, so the positive even lengths are $E_j=2(F_{j+4}-2)$ for $j\ge0$. [Golden-prefix theorem](../D5/S1/Words/Palindromes/GoldenPalindromicPrefixComplete.lean#L228)

For $m>1$, each block matrix has upper row $(1,0)$ modulo $m$. The same holds for a product of full blocks, including the empty product. Appending the first digit $mt$ of the next block gives upper-right entry $1$ modulo $m$, so the odd prefix fails $q=mu$. For $m=1$, the criterion is ordinary palindromicity. Each letter gives a doubled pair. In an odd palindrome of length at least three, reflection sends the last complete doubled pair to positions 1 and 2 in zero-based indexing. Those digits are $r$ and $s$, which are distinct. The singleton qualifies, so length $1$ is the only odd case.

Thus $L_j=E_j$ for $m>1$. For $m=1$, $L_0=1$ and $L_{j+1}=E_j$. The first ratio when $m=1$ is $1/2$. The common sequence of even-length ratios satisfies

$$
\frac{E_j}{E_{j+1}}
=\frac{2(F_{j+4}-2)}{2(F_{j+5}-2)}
=\frac{F_{j+4}-2}{F_{j+5}-2}
=\frac{F_{j+4}/F_{j+5}-2/F_{j+5}}{1-2/F_{j+5}}
\longrightarrow\frac{1}{\varphi}.
$$

The consecutive Fibonacci ratio tends to $1/\varphi$ and $2/F_{j+5}$ tends to zero. The full ratio sequence therefore converges to $1/\varphi$, which is also its upper limsup.

## Falsifier

A positive even prefix length outside the displayed list that meets the finite evaluator criterion, or a listed even length that fails it, would falsify the classification. A qualifying odd length for $m>1$, or a qualifying odd length greater than one for $m=1$, would invalidate the claimed enumeration.

## Evidence

- The settling declaration is `D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density`. Its four hypotheses are positivity of $m,r,s$ and $r\ne s$. Its conclusion uses the existing density definition with the complete Nat.nth enumeration. [Lean source](../D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.lean)
- The classification uses D5.S1.Words.goldenWord_palindromic_prefix_iff in GoldenPalindromicPrefixComplete. [Frozen record](../Golden/Frozen/state/D5/S1/Words/Palindromes/GoldenPalindromicPrefixComplete.lean.json)

## Triage

Theorem. The Scribe resolution binds the density equality for the full positive-parameter family with distinct labels, including $m=1$.

## ASSUMED-UNVERIFIED

The source locator is arXiv v2. Agreement with the journal text and exhaustive priority clearance remain unverified.
