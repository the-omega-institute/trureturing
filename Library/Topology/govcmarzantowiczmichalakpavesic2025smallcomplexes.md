---
bibkey: govcmarzantowiczmichalakpavesic2025smallcomplexes
authors: Dejan Govc, Wacław Marzantowicz, Łukasz Patryk Michalak and Petar Pavešić
year: 2025
title: Fundamental groups of small simplicial complexes
doi: null
url: https://arxiv.org/abs/2511.02586v1
claim: Theorem 4.8 classifies the groups realized by simplicial complexes on at most eight vertices. The introduction asks whether the Karoubi–Weibel invariant of the binary icosahedral group is ten.
strata_touched: []
license: citation-only
triage: anchor
---

# The binary icosahedral group on ten vertices

The Karoubi–Weibel invariant is the least vertex count of
a simplicial complex with the prescribed fundamental group.
The eight-vertex classification gives
$\operatorname{KW}(\mathrm{SL}(2,5))\ge9$.
[Theorem 4.8 and the question in the introduction](https://arxiv.org/html/2511.02586v1)

An explicit ten-vertex complex gives the upper bound.
Start with the tree edges $57,25,05,45,37,17,26$ on eight
vertices and the two additional edges $23,34$. After
contracting the tree, write $a,b$ for the additional edges
oriented increasingly. Add the following free
edge–triangle pairs from left to right.

    triangle 245 347 357 157 125 247 123 134 035 045 023 267 167 567 026 067 046 136 014
    new edge  24  47  35  15  12  27  13  14  03  04  02  67  16  56  06  07  46  36  01

The two simple cycles $017463$ and $0124637$ have words
$b^{-1}a^{-1}ba^{-1}b^{-1}a$ and $b^{-1}a^{-2}b^{-1}aba$.
Cone off the two cycles with separate new vertices. Under
$c=a^{-1}b$, $d=a^{-1}c$, and $h=c^{-1}d$, van Kampen's
presentation becomes $\langle c,h\mid c^3=h^5=(ch)^2\rangle$,
the binary icosahedral group. The remaining question is
whether there is a nine-vertex realization.
[Construction, proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1135)
