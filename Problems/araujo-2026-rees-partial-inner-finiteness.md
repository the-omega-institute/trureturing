---
slug: araujo-2026-rees-partial-inner-finiteness
bibkey: araujo2026partialinner
doi: 10.1016/j.jalgebra.2026.04.059
url: https://arxiv.org/abs/2605.00041v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fg_iff
  - D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness.inn_fp_iff
---

# Finiteness of Rees partial inner monoids

## Problem

Problem 7.4 in Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier,
arXiv:2605.00041v1, p. 24, asks “What can be said about finite generation and
finite presentability of Inn(S) for S a Rees matrix semigroup?” The result
uses Definition 3.8 and the multiplication convention of Theorem 4.2.
[Source](../Library/Semigroups/araujo2026partialinner.md)

## Motivation

The group label of a block map is a coset modulo the center. Its two block
indices and that label determine the entire nonempty local map.

## Gap

The [preregistration](https://github.com/the-omega-institute/trureturing/issues/36974)
records the bounded literature search for an explicit answer to Problem 7.4.
Ayık and Ruškuc's Main Theorem supplies the classical underlying finiteness
theory for Rees matrix semigroups with zero.
[Classical source](../Library/Semigroups/ayik1999reesgenerators.md)

## Route

Normalize the block coordinates by left multiplication by the relevant
sandwich entry. The partial action becomes inner conjugation. Composition
multiplies labels when the middle blocks match and gives the empty map
otherwise. Use endpoint support and local loops for generation. For
presentation, a finite family of connector and zero relations complements
the signed local group relations. For the converse, the absorbing zero forces
a congruence derivation at nonzero value to use only nonzero defining equations.

## Falsifier

A counterexample would be an arbitrary group and group-valued sandwich matrix
on nonempty index types for which either ordinary monoid criterion fails.
The singleton Rees carrier and the one-block nontrivial group are distinct
boundary cases because only the latter generates an empty map.

## Evidence

`brandtEquiv` identifies the literal monoid with the Brandt construction
for every nonsingleton Rees carrier. `inn_subsingleton` covers the singleton
carrier. The two finiteness declarations retain arbitrary nonempty index types,
an arbitrary group, and every group-valued sandwich matrix.

## Triage

The finite-generation and finite-presentation criteria are proved for
ordinary monoids. The theorem `inn_inverse_fg_iff` proves finite generation with the inverse
operation as well. Finite presentations in the signature including inversion remain
outside the compiled criteria. Example 3.12 answers the separate existence
clause of Problem 7.4.

## ASSUMED-UNVERIFIED

The literature search has the scope recorded in the preregistration.
A finite inverse-monoid presentation would use the congruence on terms
with inversion as well as multiplication. Its transfer to and from the
local group is outside the compiled ordinary presentation result.
