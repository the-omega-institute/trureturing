---
bibkey: mathlib2026zgroupstructure
authors: Mathlib contributors
year: 2026
title: Finite groups with cyclic Sylow subgroups in Mathlib
doi: null
url: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean
claim: A finite group with cyclic Sylow subgroups has cyclic Hall commutator and cyclic abelianization.
strata_touched:
  - D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup
license: Apache-2.0
triage: anchor
---

# Cyclic Sylow subgroups

## Verified locator

`Mathlib/GroupTheory/SpecificGroups/ZGroup.lean` at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`
defines `IsZGroup` by requiring every Sylow subgroup to be cyclic.
For finite Z-groups, `IsZGroup.isCyclic_commutator` gives a cyclic
commutator subgroup, `IsZGroup.coprime_commutator_index` makes its order
coprime to its index, and `IsZGroup.isCyclic_abelianization` gives a cyclic
abelianization.
[Pinned Z-group source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean) ·
[Definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L37-L42) ·
[Cyclicity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L136-L148) ·
[Hall property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L284-L291)

The coprime-action proof in the same module uses
`MulDistribMulAction.toMonoidHomZModOfIsCyclic` and
`ZMod.eq_one_or_isUnit_sub_one` for a cyclic `p`-group.
The linked Lean proof also uses `Subgroup.exists_left_complement'_of_coprime`,
the Schur–Zassenhaus left-complement theorem for a normal subgroup
whose order is coprime to its index.
[Coprime-action proof](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L185-L205) ·
[Pinned Schur–Zassenhaus theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SchurZassenhaus.lean#L294-L299)
