---
slug: byrne-sherwood-wilmarth-clean-handshake-conjecture-2
bibkey: byrne2026cleanhandshake
doi: 10.48550/arXiv.2610.17602
url: https://arxiv.org/abs/2610.17602v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/CleanHandshake/Complete.complete_glove_number
---

# The complete-graph clean handshake number

## Problem

Byrne, Sherwood and Wilmarth ask in Conjecture 2 whether the least number of physical gloves used by a clean handshake sequence for the complete graph on $n$ players is $n-1$ for every positive $n$. Definition 1 specifies the exact schedule and contamination rule. Each unordered pair of distinct players must shake hands once. A move uses one or two physical gloves with oriented sides. Each contact updates the side labels by union and must satisfy the source cleanliness condition. [Original paper](https://arxiv.org/pdf/2610.17602v2) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36056)

## Motivation

A single physical glove can be worn on either player's hand, but these choices leave permanent contamination labels on its sides. The conjecture asks how much reuse is possible when every pair has to meet.

## Gap

The source gives a construction using $n-1$ gloves. The missing lower bound must apply to every allowed order of handshakes and every admissible choice of glove sides.

## Route

Each touched side has one owner because its first player's label is permanent. Join the two owners of each used glove by an edge, assigning an untouched side to a dummy vertex. A component with $v$ vertices needs at least $v-1$ edges. Too few gloves force at least two components outside the dummy component with exactly one fewer edge than vertices. In the first component mark the owner of each glove's first touch, and in the second mark the owner of each last touch. Both components contain an unmarked player. Their prescribed handshake must use two different gloves. The union update transfers an earlier label from the first component to a side touched later in the second, violating cleanliness.

The upper construction gives a glove to each player except the last. All two-glove handshakes among the equipped players occur first. Their single-glove handshakes with the last player complete the schedule. For one player the schedule is empty and uses zero gloves.

## Falsifier

A clean complete-graph schedule with fewer than $n-1$ distinct physical gloves would falsify the lower bound. Incorrect treatment of repeated contact, the simultaneous updates, or same-glove moves would invalidate the source correspondence.

## Evidence

In Lean, the theorem gives the least completed schedule cost for every positive $n$. The lower bound allows an arbitrary glove type. [Formal theorem](../D5/S3/Combinatorics/CleanHandshake/Complete.lean) · [Schedule model](../D5/S3/Combinatorics/CleanHandshake/Model.lean)

## Triage

The complete-graph glove number is $n-1$ throughout the positive-order range.

## ASSUMED-UNVERIFIED

Global literature priority beyond the scope in the preregistration remains unverified.
