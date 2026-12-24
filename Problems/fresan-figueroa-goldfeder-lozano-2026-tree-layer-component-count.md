---
slug: fresan-figueroa-goldfeder-lozano-2026-tree-layer-component-count
bibkey: fresanfigueroa2026mutualvisibility
doi: 10.48550/arXiv.2610.24324
url: https://arxiv.org/html/2610.24324v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff
---

# Component counts of mutual-visibility layers in trees

## Problem

Julián A. Fresán-Figueroa, Ilán A. Goldfeder and Aldo Lozano-Piña ask in §7 of
*Reconfiguration graphs of mutual-visibility sets* (arXiv:2610.24324v1):

> For trees, can Theorem 5.5 yield closed formulas for layer-component counts?

The standing convention from §2 is finite, simple, undirected and connected
hosts. For a tree, a configuration is a set of vertices in which the unique
path between each pair contains no other selected vertex. The layer of size
$k$ is induced by configurations of cardinality $k$. Each edge slides one
token along a host edge to an unoccupied neighbor and preserves visibility.
Isolated configurations contribute one component each. The count extends to
arbitrary natural $k$, with value zero for an empty layer. [Published question](https://arxiv.org/html/2610.24324v1#S7.p3)

## Motivation

Theorem 5.5 identifies the component of a supplied configuration of size at
least three with a Cartesian product of occupied pendant subtrees. The
[Library note](../Library/GraphInvariants/fresanfigueroa2026mutualvisibility.md)
records the definitions and attribution. The closed formula counts the
components by enumerating the connected cores and neighbor subsets that can
occur. [Theorem 5.5](https://arxiv.org/html/2610.24324v1#S5.Thmtheorem5)

## Gap

The component product describes configurations reachable from a given
configuration. A count over all components additionally requires an index
that avoids duplicate representations, and a criterion for which indices can
be realized. The local constraints occur at leaves and singleton cores.

## Route

For each nonempty connected induced vertex set $K$ in $H$, put
$d_K(v)=|N_H(v)\cap K|$, $m_K(v)=|N_H(v)\setminus K|$, and
$a_K(v)=3-d_K(v)$ for $d_K(v)\leq1$, with $a_K(v)=0$ otherwise.
The count is the coefficient of $X^k$ in
$$
1+X+\mathbf{1}_{|V(H)|\geq2}X^2+
\sum_K \prod_{v\in K}
\sum_{j=a_K(v)}^{m_K(v)} \binom{m_K(v)}{j}X^j.
$$
A sum with an empty range is zero.

For $k\geq3$, take the hull of the branch vertices of the Steiner subtree
as the core. Its branch vertices and the occupancies of the components of its
complement are slide invariants. Each occupied component contains one token
and attaches to the core by one edge. Slide each token to the outside
endpoint of that edge. The resulting representative recovers the chosen
outside neighbors at every core vertex. Conversely, the attachment minimum
makes each leaf or singleton of the chosen core a branch vertex of the
resulting Steiner subtree, so the branch hull recovers the core. No outside
neighbor can attach at two distinct core vertices. Thus the choices are
independent and their sizes add. The binomial coefficients count the choices
at a vertex by size. A singleton needs at least three choices and a larger
core has at least two leaves needing at least two each, so the core sum
contributes only at degrees at least three.

## Falsifier

An exact counterexample would be a finite nonempty simple tree and a natural
layer size for which the component count, computed with the original
visibility and token-slide rules, differs from the displayed coefficient.
A failure of existence or uniqueness of an admissible core-choice index for
a component at size at least three would refute the indexing equivalence.

## Evidence

| Clause | Lean counterpart |
| --- | --- |
| Finite nonempty simple tree | `V : Type u`, `[Fintype V]`, `[DecidableEq V]`, `H : SimpleGraph V` and `H.IsTree`, whose connected field supplies nonemptiness |
| Original-host visibility and slides | `Visible` and `MixedMove` from `Model`; `Layer` induces `reconfiguration H` on equal-cardinality configurations, and `layer_adj_iff_slide` identifies its edges |
| Actual count at every natural size | `Nat.card (Layer H k).ConnectedComponent` for every `k : ℕ` |
| Core and choice classification for $k\geq3$ | `coreChoiceEquivLayerComponents` sends a qualifying `CoreChoice H k` to the actual component of its chosen-neighbor configuration |
| Binomial sum and small layers | `corePolynomial H` plus `smallLayerPolynomial V` |
| Equality | `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff` |

## Triage

The coefficient theorem answers the tree count question uniformly. The
empty configuration and the singleton layer each give one component. The
two-token layer has one component when the tree has at least two vertices
and zero otherwise. A layer with no feasible configurations has zero
components. The equivalence and count concern all finite trees. The other
questions in §7 concern separate claims.

### What the settlement shows

- **Proved.** For each $k\geq3$, every component has a unique index
  consisting of the branch hull and qualifying subsets of outside
  neighbors. Slides preserve the hull and the occupied regions of its
  complement. Each occupied region contains one token and has one
  attachment edge. Moving the token to the outside endpoint gives the
  canonical representative. Conversely, the attachment minima recover
  the same hull from the chosen endpoints.
  GID `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.coreChoiceEquivLayerComponents`.
- **Proved.** Unique attachment edges let the core vertices choose
  outside neighbors independently. The local binomial factors count
  these choices by size, so the coefficient of $X^k$ counts the
  components. This holds for every natural rank of every finite nonempty
  tree. Ranks zero and one each have one component. Rank two has one
  component for trees with at least two vertices and zero for the
  one-vertex tree. Every empty layer has zero components, including
  ranks above the maximum feasible size.
  GID `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff`.
- **Open within this settlement.** Section 7 also asks about the
  complexity of fixed-layer reachability in general hosts, which hosts
  have every nonempty layer connected, and which components cover the
  host's vertex set. [Source §7](https://arxiv.org/html/2610.24324v1#S7.p3)
- **Proved separately.** Section 7's equality between vertex connectivity
  and minimum degree for the full mixed reconfiguration graph has its
  own proof, at
  `D5/S3/Combinatorics/Graph/MutualVisibility/MinimumPair.result`.
  [Problem dossier](fresan-figueroa-goldfeder-lozano-2026-mutual-visibility-maximal-connectivity.md)

## ASSUMED-UNVERIFIED

The quoted question, §2 definitions and Theorem 5.5 attribution are verified
against arXiv:2610.24324v1. Exhaustive coverage of citing work, equivalent
formulas under other terminology and historical priority are unverified.
The bounded searches summarized in the issue do not establish global
literature absence. [Issue #43828](https://github.com/the-omega-institute/trureturing/issues/43828)
