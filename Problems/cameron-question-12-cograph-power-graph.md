---
slug: cameron-question-12-cograph-power-graph
bibkey: cameron2021graphsdefinedongroups
doi: 10.48550/arXiv.2102.11177
url: https://arxiv.org/abs/2102.11177v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.cameron_question12_false
---

# Cameron's Question 12 on cograph power graphs

## Problem

Does every cograph occur as an induced subgraph of the power graph of some finite group whose power graph is a cograph? [Question 12, §8.1](https://arxiv.org/html/2102.11177v3#Thmpreqn12)

| Source clause | Lean counterpart |
| --- | --- |
| Every cograph | For every `V : Type 0` and `Γ : SimpleGraph V`, assume `Γ.IsP4Free`. |
| Some finite group | Existential binders `G : Type 0`, `Group G` and `Finite G`. |
| Its power graph is a cograph | `(powerGraph G).IsP4Free` on all group elements. Distinct elements are adjacent when either is an integer power of the other. |
| It contains the given graph as an induced subgraph | `Γ.IsIndContained (powerGraph G)`, which is the existence of an injective graph map preserving and reflecting adjacency. |
| Negative answer | `cameron_question12_false : ¬ CameronQuestion12`. |

Every finite simple graph can be relabeled on `Fin n`, preserving and reflecting adjacency. Every finite group can be transported to `Fin m` by an equivalence, preserving powers and hence its power graph. Both carriers therefore have representatives in `Type 0`. The designated claim ranges over all source graphs on carriers in `Type 0`, and the counterexample is the finite four-cycle on `Fin 4`. The proof also refutes the embedding assertion with independently quantified carrier universes.

## Motivation

Cameron asks which cographs can be realized inside finite power graphs while the host power graph itself remains a cograph.

## Gap

The cograph condition excludes induced four-vertex paths. To use the four-cycle as a counterexample, one needs an obstruction for induced four-cycles across arbitrary element orders in finite power graphs. The single-prime restriction of Cameron, Manna and Mehatari does not address this range. [Related Lemma 3.1](https://arxiv.org/html/2010.05198v3)

## Route

An induced four-cycle gives two incomparable top cyclic subgroups with two incomparable common subgroups below them. Their intersection contains subgroups of two distinct prime orders. A full primary subgroup of one top subgroup that exceeds the intersection in its prime exponent, together with a subgroup of the intersection of a different prime order, supplies generators for an induced four-vertex path.

## Falsifier

The four-cycle is a cograph. Any finite power graph containing it as an induced subgraph also contains an induced four-vertex path, which rules out every candidate host in Question 12. The four-cycle lifts to any source universe.

## Evidence

Lean proves the literal negation of the universe-zero embedding assertion and exposes `induced_path_of_induced_cycle` for finite groups in every carrier universe. [Lean module](../D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.lean) · [Literature note](../Library/FiniteGroups/cameron2021graphsdefinedongroups.md) · [Issue #38410](https://github.com/the-omega-institute/trureturing/issues/38410)

## Triage

### What the settlement shows

The theorem `induced_path_of_induced_cycle` shows that a finite power graph with no induced four-vertex path also has no induced four-cycle. Thus both exclusions are necessary for an induced subgraph of a cograph power graph. Which graphs meeting both exclusions admit such a host remains open here. The refutation resolves Question 12.

## ASSUMED-UNVERIFIED

Coverage of later citing papers and historical priority remain unverified.
