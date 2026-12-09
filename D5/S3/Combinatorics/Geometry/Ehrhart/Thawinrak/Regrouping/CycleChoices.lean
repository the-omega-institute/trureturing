/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/CycleChoices
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cycle Choices for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DecorationFactors

set_option autoImplicit false

open Equiv Equiv.Perm Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

/-- Each nontrivial cycle is indexed by its actual permutation. A fixed point
has its own index, even though its action as a permutation is the identity. -/
abbrev Cycles {r : ℕ} (σ : Perm (Fin r)) :=
  (↥σ.cycleFactorsFinset) ⊕ {i : Fin r // σ i = i}

noncomputable def cycleSize {r : ℕ} {σ : Perm (Fin r)} : Cycles σ → ℕ :=
  Sum.elim (fun c => c.val.support.card) (fun _ => 1)

noncomputable instance {r : ℕ} (σ : Perm (Fin r)) : Fintype (Cycles σ) := by
  classical
  infer_instance

theorem prod_cycles {r : ℕ} (σ : Perm (Fin r)) {S : Type*} [CommSemiring S]
    (f : ℕ → S) :
    (∏ c : Cycles σ, f (cycleSize c)) = cycleWeight f (cycleLengths σ) := by
  classical
  have hfix : Fintype.card {i : Fin r // σ i = i} = r - σ.support.card := by
    let e : {i : Fin r // σ i = i} ≃ {i : Fin r // i ∉ σ.support} :=
      Equiv.subtypeEquivRight fun i => by simp
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [Fintype.prod_sum_type, cycleLengths, Equiv.Perm.parts_partition, cycleWeight,
    Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    Equiv.Perm.cycleType_def, Multiset.map_map]
  rw [Finset.prod_map_val]
  simp only [cycleSize, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
    Finset.card_univ, hfix, Function.comp_apply, Fintype.card_fin]
  exact congrArg (fun z : S => z * f 1 ^ (r - σ.support.card))
    (Finset.prod_coe_sort σ.cycleFactorsFinset (fun c : Perm (Fin r) => f c.support.card))

/-- Choose an exponent independently on each indexed cycle. -/
noncomputable abbrev PrincipalChoices {r : ℕ} (σ : Perm (Fin r)) :=
  ∀ c : Cycles σ, Fin (cycleSize c + 1)

noncomputable abbrev AuxiliaryChoices {r : ℕ} (σ : Perm (Fin r)) (v : ℕ) :=
  ∀ c : Cycles σ, Fin v × Fin (cycleSize c)

noncomputable def principalStat {r : ℕ} {σ : Perm (Fin r)} (a : PrincipalChoices σ) : ℕ :=
  ∑ c, (a c : ℕ)

noncomputable def auxiliaryStat {r v : ℕ} {σ : Perm (Fin r)} (a : AuxiliaryChoices σ v) : ℕ :=
  ∑ c, ((a c).2.val + 1)

theorem principalChoices_poly {r : ℕ} (σ : Perm (Fin r)) :
    (∑ a : PrincipalChoices σ, (X : ℚ[X]) ^ principalStat a) =
      cycleWeight geom (cycleLengths σ) := by
  rw [← prod_cycles σ geom]
  unfold principalStat
  simp only [← Finset.prod_pow_eq_pow_sum, geom]
  rw [← Fintype.prod_sum (fun c (j : Fin (cycleSize c + 1)) => (X : ℚ[X]) ^ (j : ℕ))]
  simp only [Fin.sum_univ_eq_sum_range]

theorem auxiliaryChoices_poly {r v : ℕ} (σ : Perm (Fin r)) :
    (∑ a : AuxiliaryChoices σ v, (X : ℚ[X]) ^ auxiliaryStat a) =
      cycleWeight (auxiliaryWeight v) (cycleLengths σ) := by
  rw [← prod_cycles σ (auxiliaryWeight v)]
  unfold auxiliaryWeight
  have h (a : AuxiliaryChoices σ v) :
      (X : ℚ[X]) ^ auxiliaryStat a = ∏ c, X ^ ((a c).2.val + 1) :=
    (Finset.prod_pow_eq_pow_sum univ (fun c => (a c).2.val + 1) X).symm
  simp only [h]
  rw [← Fintype.prod_sum (fun c (j : Fin v × Fin (cycleSize c)) => (X : ℚ[X]) ^ (j.2.val + 1))]
  apply prod_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin v, ∑ y : Fin (cycleSize c), X ^ (y.val + 1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (X : ℚ[X]) ^ (j + 1))]
  simp [nsmul_eq_mul]

end ThawinrakRegroup
