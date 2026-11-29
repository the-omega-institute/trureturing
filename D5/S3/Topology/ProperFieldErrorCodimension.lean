module

/- GID: D5/S3/Topology/ProperFieldErrorCodimension
   generality: G
   mirror-B: D5/B/S3/Topology/ProperFieldErrorCodimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.MetricSpace.ProperSpace]
   utility: none
   digest: Finite common errors bound algebraic codimension via bounded exact limits. -/

import OmegaBuild.Commands
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Finite common-error codimension over a proper normed field

The coefficient cancellation argument of Chen and Li, arXiv:2611.33696v1,
Theorem 3.2 (also Theorem 1.4), extends to every normed field whose closed
bounded sets are compact. A coordinate attaining the finite maximum norm
normalizes each kernel vector using only the scalar field. Compactness of
the finite scalar power supplies the limiting nonzero relation. Only the
algebraic codimension conclusion is asserted, with no closedness or PDE claim.
-/

compile_only_with_mathlib

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Module
open scoped Topology BigOperators

namespace D5.S3.Topology.ProperFieldErrorCodimension

private theorem bounded_relation
    (N : ℕ) {K : Type*} [NormedField K] [ProperSpace K]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K F]
    (M : Submodule K F)
    (X Y : ℕ → Type*)
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace K (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module K (Y n)]
    (T : ∀ n, X n →ₗ[K] Y n) (I : ∀ n, F →ₗ[K] Y n)
    (G : ∀ n, (Fin N → K) →ₗ[K] Y n)
    (hsolve : ∀ f : F, ∃ (u : ∀ n, X n) (c : ℕ → Fin N → K) (B : ℝ),
      0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B ∧ T n (u n) = I n f + G n (c n))
    (hlimit : ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (f : ℕ → F) (f₀ : F), Tendsto f atTop (𝓝 f₀) →
      ∀ (x : ∀ j, X (φ j)) (B : ℝ), 0 ≤ B →
        (∀ j, ‖x j‖ ≤ B) → (∀ j, T (φ j) (x j) = I (φ j) (f j)) → f₀ ∈ M)
    (v : Fin (N + 1) → F) :
    ∃ a : Fin (N + 1) → K, ‖a‖ = 1 ∧ (∑ i, a i • v i) ∈ M := by
  choose u c B hB hu using fun i => hsolve (v i)
  let C (n : ℕ) : (Fin (N + 1) → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun a => ∑ i, a i • c i n
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r a; simp [smul_smul, Finset.smul_sum] }
  have hex (n : ℕ) : ∃ a : Fin (N + 1) → K, ‖a‖ = 1 ∧ C n a = 0 := by
    have hk : LinearMap.ker (C n) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    obtain ⟨i, hi⟩ := (IsGreatest.pi_norm a).1
    change ‖a i‖ = ‖a‖ at hi
    refine ⟨(a i)⁻¹ • a, ?_, ?_⟩
    · rw [norm_smul, norm_inv, hi, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    · rw [map_smul, show C n a = 0 from ha, smul_zero]
  choose a ha hCa using hex
  obtain ⟨b, hb, φ, hφ, hab⟩ :=
    (isCompact_sphere (0 : Fin (N + 1) → K) 1).tendsto_subseq
      (fun n => by simpa only [Metric.mem_sphere, dist_zero_right] using ha n)
  have hb' : ‖b‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hb
  refine ⟨b, hb', ?_⟩
  let x (j : ℕ) : X (φ j) := ∑ i, a (φ j) i • u i (φ j)
  let f (j : ℕ) : F := ∑ i, a (φ j) i • v i
  have hf : Tendsto f atTop (𝓝 (∑ i, b i • v i)) := by
    apply tendsto_finsetSum
    intro i hi
    exact ((continuous_apply i).tendsto b |>.comp hab).smul tendsto_const_nhds
  apply hlimit φ hφ f _ hf x (∑ i, B i) (Finset.sum_nonneg (fun i _ => hB i))
  · intro j
    calc
      ‖x j‖ ≤ ∑ i, ‖a (φ j) i • u i (φ j)‖ := norm_sum_le _ _
      _ ≤ ∑ i, B i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        calc
          ‖a (φ j) i‖ * ‖u i (φ j)‖ ≤ 1 * B i :=
            mul_le_mul ((norm_le_pi_norm (a (φ j)) i).trans (le_of_eq (ha (φ j))))
              (hu i (φ j)).1 (norm_nonneg _) (by norm_num)
          _ = B i := one_mul _
  · intro j
    have hc : (∑ i, a (φ j) i • c i (φ j)) = 0 := hCa (φ j)
    dsimp [x, f]
    simp only [map_sum, map_smul, (hu _ _).2, smul_add, Finset.sum_add_distrib]
    have hcancel : (∑ i, a (φ j) i • G (φ j) (c i (φ j))) = 0 := by
      calc
        _ = G (φ j) (∑ i, a (φ j) i • c i (φ j)) := by
          simp only [map_sum, map_smul]
        _ = 0 := by rw [hc, map_zero]
    rw [hcancel, add_zero]

/-- A common family of N error directions and the bounded exact-limit criterion
force the algebraic quotient to be finite dimensional, of dimension at most N.
No completeness, closedness or continuity of the linear maps is required. -/
theorem finite_error_codimension
    (N : ℕ) {K : Type*} [NormedField K] [ProperSpace K]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K F]
    (M : Submodule K F)
    (X Y : ℕ → Type*)
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace K (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module K (Y n)]
    (T : ∀ n, X n →ₗ[K] Y n) (I : ∀ n, F →ₗ[K] Y n)
    (G : ∀ n, (Fin N → K) →ₗ[K] Y n)
    (hsolve : ∀ f : F, ∃ (u : ∀ n, X n) (c : ℕ → Fin N → K) (B : ℝ),
      0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B ∧ T n (u n) = I n f + G n (c n))
    (hlimit : ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (f : ℕ → F) (f₀ : F), Tendsto f atTop (𝓝 f₀) →
      ∀ (x : ∀ j, X (φ j)) (B : ℝ), 0 ≤ B →
        (∀ j, ‖x j‖ ≤ B) → (∀ j, T (φ j) (x j) = I (φ j) (f j)) → f₀ ∈ M) :
    FiniteDimensional K (F ⧸ M) ∧ Module.finrank K (F ⧸ M) ≤ N := by
  classical
  have hdep (v : Fin (N + 1) → F ⧸ M) : ¬ LinearIndependent K v := by
    choose w hw using fun i => M.mkQ_surjective (v i)
    obtain ⟨a, ha, hmem⟩ := bounded_relation N M X Y T I G hsolve hlimit w
    intro hv
    have hzero : ∑ i, a i • v i = 0 := by
      rw [← show (M.mkQ) (∑ i, a i • w i) = ∑ i, a i • v i by
        simp only [map_sum, map_smul, hw]]
      exact (Submodule.Quotient.mk_eq_zero M).2 hmem
    have hazero : a = 0 := funext (Fintype.linearIndependent_iff.1 hv a hzero)
    rw [hazero, norm_zero] at ha
    exact zero_ne_one ha
  have hr : Module.rank K (F ⧸ M) < (N + 1 : ℕ) := by
    apply lt_of_not_ge
    intro hle
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hle
    exact hdep v hv
  have : FiniteDimensional K (F ⧸ M) :=
    Module.rank_lt_aleph0_iff.1 (hr.trans Cardinal.natCast_lt_aleph0)
  refine ⟨inferInstance, ?_⟩
  have hn : (Module.finrank K (F ⧸ M) : Cardinal) < (N + 1 : ℕ) := by
    rwa [Module.finrank_eq_rank]
  exact Nat.le_of_lt_succ ((by exact_mod_cast hn : Module.finrank K (F ⧸ M) < N + 1))

end D5.S3.Topology.ProperFieldErrorCodimension
