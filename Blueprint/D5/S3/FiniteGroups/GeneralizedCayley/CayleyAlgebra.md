# Cayley Algebra

## Abstract

Generalized Cayley adjacency and right-coset capacities.

Connection-set admissibility gives the simple graph adjacency relation. Counting neighbors in the subgroup reduces to measuring a right-coset intersection. Translation by a member of a forbidden subgroup gives the two cases of the exterior capacity.

**Definition 1.1 (rightCoset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set Hx consists of the products h·x for h in H.

**Definition 1.2 (leftCoset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.leftCoset`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.leftCoset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set xH consists of the products x·h for h in H.

**Definition 1.3 (TAlpha).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.TAlpha`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.TAlpha` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The set of elements g such that α(g) equals the inverse of g.

**Definition 1.4 (iota).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The map sending g to α(g⁻¹).

**Definition 1.5 (omega).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.omega`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.omega` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The forbidden set W is the image of the map x ↦ α(x⁻¹)·x.

**Definition 1.6 (Omega).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Omega`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Omega` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The set of elements of TAlpha outside W.

**Definition 1.7 (inverseImage).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.inverseImage`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.inverseImage` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The inverse of a set S consists of the elements whose group inverse lies in S.

**Definition 1.8 (Admissible).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Admissible`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Admissible` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

A connection set is disjoint from W and its image under α is its set of inverses.

**Definition 1.9 (generalizedCayleyGraph).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.generalizedCayleyGraph`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.generalizedCayleyGraph` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The simple graph is built from the relation α(g⁻¹)·h ∈ S. For an admissible S and involutory α this relation is exactly adjacency.

**Definition 1.10 (neighborCount).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.neighborCount`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.neighborCount` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The finite cardinality of vertices in C adjacent to the given vertex.

**Definition 1.11 (IsRegularSet).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.IsRegularSet`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.IsRegularSet` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Every vertex in C has exactly a neighbors in C, and every vertex outside C has exactly b neighbors in C.

**Definition 1.12 (IsPerfectCode).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.IsPerfectCode`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.IsPerfectCode` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

A perfect code is a (0,1)-regular set.

**Definition 1.13 (SubgroupRegularSet).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.SubgroupRegularSet`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.SubgroupRegularSet` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

There exists an admissible connection set whose generalized Cayley graph makes the carrier of H an (a,b)-regular set.

**Definition 1.14 (SubgroupPerfectCode).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.SubgroupPerfectCode`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.SubgroupPerfectCode` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

There exists an admissible connection set whose generalized Cayley graph makes the carrier of H a perfect code.

**Definition 1.15 (AlphaInvariant).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.AlphaInvariant`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.AlphaInvariant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every h in H has α(h) in H. Involutivity gives equality of the image with H.

**Definition 1.16 (OmegaIsSubgroup).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.OmegaIsSubgroup`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.OmegaIsSubgroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There exists a subgroup with carrier exactly W.

**Theorem 1.17 (iota_mul).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_mul`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} (x y : G), iota α (x * y) = iota α y * iota α x

**Theorem 1.18 (iota_involutive).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → Function.Involutive (iota α)

**Theorem 1.19 (omega_fixed).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.omega_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.omega_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {w : G}, w ∈ omega α → iota α w = w

**Theorem 1.20 (fixed_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {x : G}, iota α x = x ↔ x ∈ TAlpha α

**Theorem 1.21 (alpha_mem_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.alpha_mem_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.alpha_mem_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), α x ∈ H ↔ x ∈ H

**Theorem 1.22 (iota_mem_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_mem_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_mem_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), iota α x ∈ H ↔ x ∈ H

**Theorem 1.23 (admissible_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.admissible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.admissible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {S : Set G}, Admissible α S ↔ Disjoint S (omega α) ∧ ∀ (x : G), iota α x ∈ S ↔ x ∈ S

**Theorem 1.24 (graph_adj_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.graph_adj_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.graph_adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {S : Set G}, Admissible α S → ∀ (x y : G), (generalizedCayleyGraph α S).Adj x y ↔ iota α x * y ∈ S

**Theorem 1.25 (neighbor_count_rightCoset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.neighbor_count_rightCoset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.neighbor_count_rightCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {S : Set G}, Admissible α S → ∀ (x : G), neighborCount (generalizedCayleyGraph α S) (↑H) x = (S ∩ rightCoset H x).ncard

**Definition 1.26 (twist).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The twisted translation by h sends x to h⁻¹·x·α(h).

**Theorem 1.27 (twist_commutes).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_commutes`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_commutes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ (h x : G), iota α (twist α h x) = twist α h (iota α x)

**Theorem 1.28 (twist_inverse).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} (h x : G), twist α h⁻¹ (twist α h x) = x

**Theorem 1.29 (twist_omega).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_omega`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_omega` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ (h x : G), twist α h x ∈ omega α ↔ x ∈ omega α

**Theorem 1.30 (rightCoset_eq_of_mem).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_eq_of_mem`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_eq_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {x y : G}, y ∈ rightCoset H x → rightCoset H y = rightCoset H x

**Theorem 1.31 (twist_rightCoset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_rightCoset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_rightCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {H : Subgroup G} (h x : G), h ∈ H → twist α h '' rightCoset H x = rightCoset H (x * α h)

**Definition 1.32 (D).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.D`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.D` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The double coset HxH of x.

**Theorem 1.33 (iota_doubleCoset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_doubleCoset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_doubleCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), iota α '' D H x = D H (iota α x)

**Theorem 1.34 (twist_transitive_on_rows).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_transitive_on_rows`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_transitive_on_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x y : G}, y ∈ D H x → ∃ h ∈ H, twist α h '' rightCoset H x = rightCoset H y

**Theorem 1.35 (rightCoset_self).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_self`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] (H : Subgroup G) (x : G), x ∈ rightCoset H x

**Theorem 1.36 (rightCoset_eq_image).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_eq_image`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_eq_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] (H : Subgroup G) (x : G), rightCoset H x = (fun h => h * x) '' ↑H

**Theorem 1.37 (rightCoset_card).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_card`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] (H : Subgroup G) (x : G), (rightCoset H x).ncard = (↑H).ncard

**Theorem 1.38 (rightCoset_one).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_one`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] (H : Subgroup G), rightCoset H 1 = ↑H

**Theorem 1.39 (mem_iff_coset_eq).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.mem_iff_coset_eq`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.mem_iff_coset_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] (H : Subgroup G) (x : G), x ∈ H ↔ rightCoset H x = ↑H

**Theorem 1.40 (capacity_of_intersects).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.capacity_of_intersects`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.capacity_of_intersects` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} (K : Subgroup G) {x : G}, (rightCoset H x ∩ ↑K).Nonempty → (rightCoset H x \ ↑K).ncard = (↑H \ ↑K).ncard

**Definition 1.41 (Lmin).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Lmin`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Lmin` (`✓ std3`).

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

For proper H, take the minimum of the cardinalities of Hx outside W over all x outside H. The definition assigns zero when there are no exterior elements.

**Theorem 1.42 (le_Lmin_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.le_Lmin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.le_Lmin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {H : Subgroup G} [inst_1 : Fintype G], ↑H ≠ Set.univ → ∀ (b : ℕ), b ≤ Lmin α H ↔ ∀ x ∉ H, b ≤ (rightCoset H x \ omega α).ncard

**Theorem 1.43 (Lmin_eq_piecewise).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Lmin_eq_piecewise`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Lmin_eq_piecewise` (`✓ std3`). ∎

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

For proper H with W a subgroup, the exterior minimum equals the size of H when W is contained in H, and the size of H outside W otherwise.

**Theorem 1.44 (iota_rightCoset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_rightCoset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_rightCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), Function.Involutive ⇑α → iota α '' rightCoset H x = leftCoset H (iota α x)

**Theorem 1.45 (doubleCoset_cells).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.doubleCoset_cells`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.doubleCoset_cells` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} (x r s : G), r ∈ D H x → s ∈ D H x → (rightCoset H r ∩ leftCoset H s).Nonempty ∧ (rightCoset H r ∩ leftCoset H s).ncard = (rightCoset H x ∩ leftCoset H x).ncard

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Admissible`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.AlphaInvariant`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.D`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.IsPerfectCode`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.IsRegularSet`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Lmin`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Lmin_eq_piecewise`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.Omega`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.OmegaIsSubgroup`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.SubgroupPerfectCode`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.SubgroupRegularSet`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.TAlpha`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.admissible_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.alpha_mem_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.capacity_of_intersects`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.doubleCoset_cells`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.fixed_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.generalizedCayleyGraph`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.graph_adj_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.inverseImage`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_doubleCoset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_involutive`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_mem_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_mul`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.iota_rightCoset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.le_Lmin_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.leftCoset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.mem_iff_coset_eq`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.neighborCount`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.neighbor_count_rightCoset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.omega`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.omega_fixed`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_card`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_eq_image`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_eq_of_mem`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_one`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.rightCoset_self`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_commutes`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_inverse`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_omega`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_rightCoset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra.twist_transitive_on_rows`
