---
slug: tothmeresz-2026-hypergraph-embedding-ct-min
bibkey: tothmeresz2026hypergraphtutte
doi: 10.37236/13306
url: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result
---

# Tóthmérész Problem 62 on hypergraph embedding activities

## Problem

For each finite connected hypergraph with a ribbon structure and a base, does
one decision tree realize both embedding activity sets as minimum computation-tree
activity sets on every hypertree? [Journal, Problem 62](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf#page=32)

## Motivation

The embedding and computation-tree orders use the same earlier-label transfer
tests. Embedding orders come from based tours, while computation-tree orders
must share each next label among hypertrees with the same observed history.

## Gap

The existence of a decision tree for each based ribbon hypergraph was posed in
Problem 62. The problem issue gives the exact universal statement and the
literature search scope. [Problem issue](https://github.com/the-omega-institute/trureturing/issues/46122)

## Route

A connected incidence graph with five emerald nodes, four violet nodes and
twelve incidences gives the obstruction. At the root, the
hypertree `00111` forces the label `b`. In the child where its coordinate
is one, each other label admits an earlier transfer in the embedding order for
some hypertree in that child. Its transfer through `b` would force a four-cycle
in a spanning tree. [Counterexample](https://github.com/the-omega-institute/trureturing/issues/46122#issuecomment-7893746784)

## Falsifier

A decision tree matching the embedding activities on the selected hypertrees
would falsify the local obstruction. A valid root must work on `00111` and
its `b = 1` child must use a single label on all four obstructing hypertrees.

## Evidence

The Lean module gives the closed `claim` and proves `result : ¬ claim`.
Selected tree degrees and Jaeger tours give the positive transfers. Uniqueness of
paths in a spanning tree rules out the transfers that would force four-cycles.
[Lean module](../D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.lean)

## Triage

### What the settlement shows

The universal statement fails for a five-hyperedge example. An obstruction can
already occur at the second query even though a common root is available. The
four-hyperedge instance in Figure 9 admits a minimum computation tree, as
verified in the accompanying counterexample record. The obstruction concerns
equality of the two activity sets for each hypertree. The polynomial identities
proved in the paper apply independently of that equality.
[Counterexample and Figure 9 computation](https://github.com/the-omega-institute/trureturing/issues/46122#issuecomment-7893746784)

## ASSUMED-UNVERIFIED

The literature review covered the cited journal article and arXiv:2310.20639v2.
Crossref and OpenAlex each recorded a citing-work count of zero for DOI
10.37236/13306. The OpenAlex citing-work listing query returned HTTP 429.
Publication priority and minimality of the five-hyperedge witness remain
unverified.
