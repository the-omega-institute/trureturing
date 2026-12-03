---
bibkey: itzlinger2026gridfibered
authors: Paul Leon Itzlinger
year: 2026
title: Grid Diagrams of Fibered Knots
doi: null
url: https://arxiv.org/abs/2602.02642v1
claim: Questions 2.7 and 4.1 ask about nice grids. Table 1 lists 12n_79 among the cases without a known nice grid in the search, and the final section asks about a minimal nice grid for 9_42.
strata_touched: []
license: citation-only
triage: anchor
---

# Nice grids for two named knots

In Itzlinger's terminology, a grid is nice if exactly one state
attains the tighter row or column bound on the Alexander grading.
A stabilization, adjacent exchanges and a destabilization give a
size-12 nice grid for \(12n_{79}\). A change of planar cut in Figure 4
gives a size-8 nice grid for \(9_{42}\). Their arc indices prove
minimality in both cases.
[Original questions](https://arxiv.org/abs/2602.02642v1)
· [KnotInfo for 12n_79](https://knotinfo.org/results.php?searchmode=singleknot&singleknot=12n_79)
· [Arc-index table](https://arxiv.org/abs/1010.2916)

Using the zero-based rows of the \(X\) and \(O\) marks in each
column, the two certificates have the following coordinates.

    12n_79
    X = (4,9,1,5,6,3,11,7,2,8,0,10)
    O = (11,3,7,8,4,0,5,9,10,1,2,6)

    9_42
    X = (1,7,0,5,6,2,3,4)
    O = (6,2,3,1,4,5,7,0)

The row minima of the winding matrix form a bipartite graph.
Successively deleting forced edges yields its unique perfect
matching in each case. The two highest realized Alexander
gradings are \(2\) and \(1\), with a unique state at \(2\).

The starting size-12 KnotInfo grid has 1,211 grids in its
commutation class modulo toroidal shifts. Each has at least two
Alexander-maximal states in each orientation. The size-13 intermediate
grid allows the replay to reach a different size-12 class.
[Move sequence, assignment certificates and exhaustive replay](https://github.com/the-omega-institute/trureturing-requests/issues/1157#issuecomment-7319215244)

A change of planar cut subtracts one row and one column from
the winding matrix up to coordinate relabeling and a constant.
Every perfect matching therefore changes its total cost by the
same amount. The minimizing state is intrinsic to the toroidal
grid, while the row and column bounds may change. For the
oriented grid of Figure 4, 39 of the 64 cuts attain at least
one bound and 9 attain both. The general grid existence questions
remain open in the literature checked.
[Proof, grid moves and independent verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1157)

## Diagonal knots and their positive cables

If a knot grid has all O marks on the northwest-to-southeast
diagonal in one cut, its unique Alexander-maximal state
attains both of Itzlinger's bounds in every planar cut.
The diagonal matching minimizes each row and each column
of the winding matrix in the aligned cut. A shortest cycle
of tied assignments would give a proper interval invariant
under the marking permutation. The knot condition makes
that permutation a single cycle. The row and column terms
in the change-of-cut formula transfer attainment from all
aligned cuts to every pair of cut lines.
[Kubota's uniqueness theorem](https://arxiv.org/pdf/2502.02939v4)

For each knot with an O-diagonal grid and each fixed
\(p\ge2\), every sufficiently positive \((p,q)\)-cable
with \(\gcd(p,q)=1\), in the Seifert framing, also has an
O-diagonal grid. Replace each square by a \(p\)-by-\(p\)
block. Keep the O blocks diagonal and choose the X
permutations to control their positive permutation braids.
The counted O elbows give half twists. Crossing-free
diagonal stabilizations raise their number by two at a
time and thereby add a full twist. The selected X
permutations give the remaining turns of the cable.
The blackboard-to-Seifert change adds \(p\) times the
writhe. The construction iterates and reflection
gives the analogous mirrored family.
[Grid cabling and framing](https://arxiv.org/pdf/1903.12256v3#page=6)
· [Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1157#issuecomment-7328151736)

## Exact minimum grids for positive iterated torus cables

Let \(K_0=T(a,b)\) for coprime \(2\le a<b\), with
\(N_0=a+b\) and \(R_0=ab\). At stage \(i\), take the
Seifert-framed \((p_i,q_i)\)-cable, where \(p_i\ge2\),
\(\gcd(p_i,q_i)=1\), and \(q_i>p_iR_{i-1}\). Its arc index,
minimum size of a nice grid and diagonal arc index are all
\[
N_i=p_iN_{i-1}+q_i-p_iR_{i-1},\qquad R_i=p_iq_i.
\]
The construction is nice in every planar cut. For one cable
the formula is \(q-p(ab-a-b)\). Mirroring preserves the arc
index and minimum nice-grid size.

Enlarge one diagonal O block by \(h=q-pR\) rows and columns.
With the other blocks of width \(p\), its internal X marks
produce \(h\) additional cyclic turns of the \(p\) lanes.
The ordered braid in the blackboard tube gives the stated
Seifert cable. Etnyre–Honda's negative-cabling theorem gives
maximal Thurston–Bennequin number \(-pq\) for the mirror.
The positive Bennequin bound and Matsuda's arc-index bound
then give the lower bound attained by the constructed grid.

The \((2,13)\)-cable of the positive trefoil has minimum
size \(11\). Its diagonal grid has zero-based X rows
\((4,5,7,8,6,9,10,0,1,2,3)\) listed by column.
[Contact cabling theorem](https://arxiv.org/abs/math/0306330)
· [Proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1157#issuecomment-7338043247)
