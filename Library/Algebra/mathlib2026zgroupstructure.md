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

In the pinned Z-group module, `IsZGroup` requires every Sylow subgroup to
be cyclic. The results `IsZGroup.isCyclic_commutator`,
`IsZGroup.coprime_commutator_index` and the cyclic abelianization instance
give the three structural inputs. The conjugation proof uses
`MulDistribMulAction.toMonoidHomZModOfIsCyclic` and
`ZMod.eq_one_or_isUnit_sub_one` in the same module. Schur–Zassenhaus provides
the complement of a normal Hall subgroup.
[Z-group source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean) · [Schur–Zassenhaus source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/SchurZassenhaus.lean)
