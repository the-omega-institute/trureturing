/- GID: D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/BerezaMeasurementSimplexLift
   mirror-E: none(waiver:pure-structural-proof)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Adjoint]
   utility: none
   digest: Weighted orthocentric simplex lifts of nonminimal strictly s-tight measurements. -/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Orthocentric simplex lifts of nonminimal strictly s-tight measurements

Bereza–Słomczyński–Szymusiak, arXiv:2608.00809v1, §8.4(i), printed p. 30.
Definitions 3 and 6 fix the measurement and scalability conventions.
Theorem 7(b) gives the orthocentre criterion used in the converse.
Heineken–Morillas–Tarazaga, arXiv:1904.00920v3, Theorem 4.10, gives the
balanced Parseval frame projection from a regular simplex.
-/

open scoped BigOperators InnerProductSpace
open Finset Module

namespace Bereza38446

section Geometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure PositiveBarycentric (R : Fin n → E) (p : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  sum_one : ∑ i, p i = 1
  center : ∑ i, p i • R i = 0

/-- The negative constant off-diagonal Gram condition at zero. -/
private def AcuteGram (R : Fin n → E) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ i j, i ≠ j → ⟪R i, R j⟫_ℝ = -σ

/-- The line from each vertex toward zero is normal to the opposing facet. -/
def AltitudesAtZero (R : Fin n → E) : Prop :=
  ∀ i, R i ∈ (vectorSpan ℝ (R '' {j | j ≠ i}))ᗮ

/-- Every angle between distinct edges at a vertex is strictly acute. -/
def AcuteAngles (R : Fin n → E) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    InnerProductGeometry.angle (R i - R k) (R j - R k) ∈ Set.Ioo 0 (Real.pi / 2)

private theorem weight_lt_one {R : Fin n → E} {p : Fin n → ℝ} (h : PositiveBarycentric R p)
    (hn : 2 ≤ n) (j : Fin n) : p j < 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    exact Nat.zero_ne_one hv
  obtain ⟨i, hij⟩ : ∃ i : Fin n, i ≠ j := by
    by_cases hj : a = j
    · exact ⟨b, by simpa [← hj] using hab.symm⟩
    · exact ⟨a, hj⟩
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ _⟩
  have hp : 0 < ∑ i ∈ univ.erase j, p i :=
    sum_pos' (fun k _ => (h.pos k).le) ⟨i, hi, h.pos i⟩
  have hs := sum_erase_add univ p (mem_univ j)
  rw [h.sum_one] at hs
  linarith

private theorem offDiagonal_of_altitudes {R : Fin n → E} (hn : 2 ≤ n)
    (h : AltitudesAtZero R) :
    ∃ β : ℝ, ∀ i j, i ≠ j → ⟪R i, R j⟫_ℝ = β := by
  have row (i j k : Fin n) (hj : j ≠ i) (hk : k ≠ i) :
      ⟪R i, R j⟫_ℝ = ⟪R i, R k⟫_ℝ := by
    have hd : R j - R k ∈ vectorSpan ℝ (R '' {j | j ≠ i}) := by
      rw [vectorSpan_def]
      exact Submodule.subset_span
        ⟨R j, ⟨j, hj, rfl⟩, R k, ⟨k, hk, rfl⟩, rfl⟩
    have hz : ⟪R j - R k, R i⟫_ℝ = 0 := h i _ hd
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at hz
    exact hz
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hba : b ≠ a := by
    intro he
    have hv := congrArg Fin.val he
    exact Nat.one_ne_zero hv
  refine ⟨⟪R a, R b⟫_ℝ, fun i j hij => ?_⟩
  by_cases hia : i = a
  · subst i
    exact row a j b hij.symm hba
  · calc
      ⟪R i, R j⟫_ℝ = ⟪R i, R a⟫_ℝ := row i j a hij.symm (Ne.symm hia)
      _ = ⟪R a, R i⟫_ℝ := real_inner_comm _ _
      _ = ⟪R a, R b⟫_ℝ := row a i b hia hba

private theorem altitudes_of_offDiagonal {R : Fin n → E} {β : ℝ}
    (hg : ∀ i j, i ≠ j → ⟪R i, R j⟫_ℝ = β) : AltitudesAtZero R := by
  intro i
  rw [vectorSpan_def, Submodule.mem_orthogonal]
  have hs : Submodule.span ℝ ((R '' {j | j ≠ i}) -ᵥ (R '' {j | j ≠ i})) ≤
      (ℝ ∙ R i)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    change R j - R k ∈ (ℝ ∙ R i)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪R i, R j - R k⟫_ℝ = 0
    rw [inner_sub_right, hg i j (Ne.symm hj), hg i k (Ne.symm hk), sub_self]
  intro v hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hv)

private theorem diagonal_relation {R : Fin n → E} {p : Fin n → ℝ} {β : ℝ}
    (h : PositiveBarycentric R p) (hg : ∀ i j, i ≠ j → ⟪R i, R j⟫_ℝ = β)
    (j : Fin n) : p j * ⟪R j, R j⟫_ℝ + (1 - p j) * β = 0 := by
  have hc := congrArg (fun x : E => ⟪x, R j⟫_ℝ) h.center
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hc
  have hp : ∑ i ∈ univ.erase j, p i = 1 - p j := by
    have hs := sum_erase_add univ p (mem_univ j)
    rw [h.sum_one] at hs
    linarith
  have he : ∑ i ∈ univ.erase j, p i * ⟪R i, R j⟫_ℝ =
      ∑ i ∈ univ.erase j, p i * β :=
    sum_congr rfl fun i hi => by rw [hg i j (mem_erase.mp hi).1]
  rw [← sum_erase_add _ _ (mem_univ j), he, ← sum_mul, hp] at hc
  linarith

/-- The full Gram matrix in terms of the positive barycentric weights of the origin. -/
def SignedGram (R : Fin n → E) (p : Fin n → ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ i j,
    ⟪R i, R j⟫_ℝ = σ * ((if i = j then (p i)⁻¹ else 0) - 1)

private theorem signedGram_of_acuteGram {R : Fin n → E} {p : Fin n → ℝ}
    (hp : PositiveBarycentric R p) (hg : AcuteGram R) : SignedGram R p := by
  classical
  obtain ⟨σ, hσ, hg⟩ := hg
  refine ⟨σ, hσ, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have h := diagonal_relation hp hg i
    field_simp [(hp.pos i).ne']
    nlinarith
  · rw [ite_eq_right hij, hg i j hij]
    ring

private theorem acuteGram_iff_geometry {R : Fin n → E} {p : Fin n → ℝ}
    (hn : 2 ≤ n) (hR : AffineIndependent ℝ R) (hp : PositiveBarycentric R p) :
    AcuteGram R ↔ AltitudesAtZero R ∧ AcuteAngles R := by
  constructor
  · rintro ⟨σ, hσ, hg⟩
    refine ⟨altitudes_of_offDiagonal hg, fun i j k hij hik hjk => ?_⟩
    constructor
    · apply lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _)
      intro hz
      obtain ⟨_, r, hr, he⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hz.symm
      have hdot := congrArg (fun x : E => ⟪R i, x⟫_ℝ) he
      simp only [inner_smul_right, inner_sub_right, hg i j hij, hg i k hik,
        sub_self] at hdot
      have hpos : 0 < r * (⟪R i, R i⟫_ℝ - -σ) :=
        mul_pos hr (by linarith [real_inner_self_nonneg (x := R i)])
      exact hpos.ne' hdot.symm
    · apply lt_of_not_ge
      intro hangle
      have hdot := InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr hangle
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hg i j hij, hg i k hik,
        hg k j hjk.symm] at hdot
      linarith [real_inner_self_nonneg (x := R k)]
  · rintro ⟨ha, _⟩
    obtain ⟨β, hg⟩ := offDiagonal_of_altitudes hn ha
    refine ⟨-β, ?_, by simpa using hg⟩
    by_contra! hb
    have hβ : 0 ≤ β := by linarith
    have hz (j : Fin n) : R j = 0 := by
      have hpos := mul_nonneg (sub_nonneg.mpr (weight_lt_one hp hn j).le) hβ
      have hd := diagonal_relation hp hg j
      have hd0 := real_inner_self_nonneg (x := R j)
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      apply le_antisymm _ hd0
      exact nonpos_of_mul_nonpos_left (by linarith) (hp.pos j)
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val (hR.injective ((hz a).trans (hz b).symm)))

private theorem full_span [FiniteDimensional ℝ E] {R : Fin n → E}
    (hn : 1 ≤ n) (hR : AffineIndependent ℝ R) (hd : finrank ℝ E = n - 1) :
    Submodule.span ℝ (Set.range R) = ⊤ := by
  have ha : affineSpan ℝ (Set.range R) = ⊤ := by
    apply hR.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp only [Fintype.card_fin, hd]
    omega
  have hs := affineSpan_le_toAffineSubspace_span (k := ℝ) (s := Set.range R)
  rw [ha] at hs
  exact eq_top_iff.mpr fun x _ => hs (AffineSubspace.mem_top ℝ E x)

private noncomputable def covariance (R : Fin n → E) (p : Fin n → ℝ) : E →ₗ[ℝ] E :=
  ∑ i, p i • (InnerProductSpace.rankOne ℝ (R i) (R i)).toLinearMap

private theorem covariance_apply (R : Fin n → E) (p : Fin n → ℝ) (x : E) :
    covariance R p x = ∑ i, (p i * ⟪x, R i⟫_ℝ) • R i := by
  simp [covariance, LinearMap.sum_apply, InnerProductSpace.rankOne_apply, real_inner_comm, mul_smul]

private theorem covariance_of_gram [FiniteDimensional ℝ E] {R : Fin n → E} {p : Fin n → ℝ}
    (hn : 1 ≤ n) (hR : AffineIndependent ℝ R) (hd : finrank ℝ E = n - 1)
    (hp : PositiveBarycentric R p) {σ : ℝ}
    (hg : ∀ i j, i ≠ j → ⟪R i, R j⟫_ℝ = -σ) :
    covariance R p = σ • LinearMap.id := by
  apply LinearMap.ext_on_range (full_span hn hR hd)
  intro j
  rw [covariance_apply, ← sum_erase_add _ _ (mem_univ j)]
  have hdot : p j * ⟪R j, R j⟫_ℝ = σ * (1 - p j) := by
    linarith [diagonal_relation hp hg j]
  have hc : ∑ i ∈ univ.erase j, p i • R i = -(p j • R j) := by
    rw [eq_neg_iff_add_eq_zero, sum_erase_add, hp.center]
    exact mem_univ _
  have he : ∑ i ∈ univ.erase j, (p i * ⟪R j, R i⟫_ℝ) • R i =
      ∑ i ∈ univ.erase j, (-σ) • (p i • R i) := by
    apply sum_congr rfl
    intro i hi
    rw [hg j i (mem_erase.mp hi).1.symm, smul_smul, mul_comm (p i)]
  rw [he, ← smul_sum, hc, hdot, smul_neg, neg_smul, neg_neg, smul_smul, ← add_smul]
  simp [mul_sub]

end Geometry

section Dilation

variable {n : ℕ}

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev Hyperplane (u : Coordinates n) : Submodule ℝ (Coordinates n) :=
  (ℝ ∙ u)ᗮ

private noncomputable def unitVertex (u : Coordinates n) (i : Fin n) : Coordinates n :=
  (u i)⁻¹ • EuclideanSpace.single i 1 - u

private theorem unitVertex_mem (u : Coordinates n) (hu : ⟪u, u⟫_ℝ = 1)
    (hpos : ∀ i, 0 < u i) (i : Fin n) :
    unitVertex u i ∈ Hyperplane u := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, unitVertex,
    inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, hu]
  simp [(hpos i).ne']

private noncomputable def liftVertex (u : Coordinates n) (hu : ⟪u, u⟫_ℝ = 1)
    (hpos : ∀ i, 0 < u i) (scale : ℝ) (i : Fin n) : Hyperplane u :=
  scale • ⟨unitVertex u i, unitVertex_mem u hu hpos i⟩

private theorem hyperplane_dimension (u : Coordinates n) (hu : ⟪u, u⟫_ℝ = 1) :
    finrank ℝ (Hyperplane u) = n - 1 := by
  have hne : u ≠ 0 := by
    rintro rfl
    simp at hu
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at h
  change 1 + finrank ℝ (Hyperplane u) = n at h
  omega

private theorem unitVertex_gram (u : Coordinates n) (hu : ⟪u, u⟫_ℝ = 1)
    (hpos : ∀ i, 0 < u i) (i j : Fin n) :
    ⟪unitVertex u i, unitVertex u j⟫_ℝ = (if i = j then (u i ^ 2)⁻¹ else 0) - 1 := by
  simp only [unitVertex, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    hu, RCLike.conj_to_real, map_one, one_mul]
  by_cases hij : i = j
  · subst j
    simp [pow_two, (hpos i).ne']
  · simp [hij, Ne.symm hij, (hpos i).ne', (hpos j).ne']

private theorem canonical_simplex (u : Coordinates n) (hu : ⟪u, u⟫_ℝ = 1)
    (hpos : ∀ i, 0 < u i) (scale : ℝ) (hscale : 0 < scale) :
    AffineIndependent ℝ (liftVertex u hu hpos scale) ∧
      PositiveBarycentric (liftVertex u hu hpos scale) (fun i => u i ^ 2) ∧
      AcuteGram (liftVertex u hu hpos scale) := by
  let R := liftVertex u hu hpos scale
  have hcoord (i j : Fin n) :
      (R i : Coordinates n) j = scale * ((if j = i then (u i)⁻¹ else 0) - u j) := by
    change (scale • unitVertex u i) j = _
    simp only [unitVertex, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split <;> simp_all
  have hsum (s : Finset (Fin n)) (a : Fin n → ℝ) (j : Fin n) (hj : j ∈ s) :
      (∑ i ∈ s, a i • R i : Hyperplane u).val j =
        scale * (a j / u j - (∑ i ∈ s, a i) * u j) := by
    let ev : Hyperplane u →ₗ[ℝ] ℝ :=
      (PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) j).comp (Hyperplane u).subtype
    change ev (∑ i ∈ s, a i • R i) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    change ∑ i ∈ s, a i * (R i : Coordinates n) j = _
    simp only [hcoord]
    simp_rw [mul_left_comm _ scale]
    rw [← mul_sum]
    simp_rw [mul_sub]
    rw [← mul_sub, sum_sub_distrib, ← sum_mul]
    simp [mul_ite, hj, div_eq_mul_inv]
  refine ⟨?_, ⟨fun i => sq_pos_of_pos (hpos i), ?_, ?_⟩, ?_⟩
  · rw [affineIndependent_iff]
    intro s a ha hs j hj
    have hz := hsum s a j hj
    rw [hs, ha, zero_mul, sub_zero] at hz
    exact (div_eq_zero_iff.mp (mul_eq_zero.mp hz.symm |>.resolve_left hscale.ne')).resolve_right
      (hpos j).ne'
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, pow_two] using hu
  · apply Subtype.ext
    ext j
    rw [hsum univ (fun i => u i ^ 2) j (mem_univ _)]
    have hsum_u : ∑ i, u i ^ 2 = 1 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, pow_two] using hu
    simp only [hsum_u, one_mul]
    have hj : u j ^ 2 / u j = u j := by field_simp
    rw [hj, sub_self, mul_zero]
    rfl
  · refine ⟨scale ^ 2, sq_pos_of_pos hscale, fun i j hij => ?_⟩
    change ⟪scale • unitVertex u i, scale • unitVertex u j⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, unitVertex_gram u hu hpos,
      ite_eq_right hij]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The positive scalings and the operator identity of Definition 3, equation (5). -/
def StrictSTight (ψ : Fin n → H) : Prop :=
  ∃ (s : Fin n → ℝ) (A : ℝ), (∀ i, 0 < s i) ∧ 0 < A ∧
    ∀ x : H, (∑ i, (s i ^ 2 * ⟪x, ψ i⟫_ℝ) • ψ i) = A • x

/-- Pointwise form of the coisometry equation (QQ^*=I). -/
def Coisometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : E →ₗ[ℝ] H) : Prop :=
  ∀ x, Q (Q.adjoint x) = x

private noncomputable def synthesis (v : Fin n → H) : Coordinates n →ₗ[ℝ] H :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ v

omit [FiniteDimensional ℝ H] in
private theorem synthesis_apply (v : Fin n → H) (z : Coordinates n) :
    synthesis v z = ∑ i, z i • v i :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr_apply_fintype ℝ v z

omit [FiniteDimensional ℝ H] in
private theorem synthesis_single (v : Fin n → H) (i : Fin n) :
    synthesis v (EuclideanSpace.single i 1) = v i := by
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr_basis ℝ v i

private theorem synthesis_adjoint_coord (v : Fin n → H) (x : H) (i : Fin n) :
    ((synthesis v).adjoint x : Coordinates n) i = ⟪x, v i⟫_ℝ := by
  rw [← EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_apply,
    LinearMap.adjoint_inner_left, synthesis_single]

private theorem restriction_coisometry {T : Coordinates n →ₗ[ℝ] H} (hT : Coisometry T)
    {u : Coordinates n} (hu : T u = 0) :
    (∀ x, T.adjoint x ∈ Hyperplane u) ∧ Coisometry (T.comp (Hyperplane u).subtype) := by
  have him (x : H) : T.adjoint x ∈ Hyperplane u := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, T.adjoint_inner_left, hu,
      inner_zero_right]
  refine ⟨him, fun x => ?_⟩
  let Q := T.comp (Hyperplane u).subtype
  have hQ : Q.adjoint x = ⟨T.adjoint x, him x⟩ := by
    apply ext_inner_right ℝ
    intro y
    rw [Q.adjoint_inner_left]
    change ⟪x, T (y : Coordinates n)⟫_ℝ = ⟪T.adjoint x, (y : Coordinates n)⟫_ℝ
    exact (T.adjoint_inner_left y x).symm
  change Q (Q.adjoint x) = x
  rw [hQ]
  exact hT x

private theorem forward_canonical {ψ : Fin n → H} {c : Fin n → ℝ} (hn : 1 ≤ n)
    (hc : ∀ i, 0 < c i) (hcl : ∑ i, c i • ψ i = 0)
    {s : Fin n → ℝ} {A : ℝ} (hs : ∀ i, 0 < s i) (hA : 0 < A)
    (hframe : ∀ x : H, (∑ i, (s i ^ 2 * ⟪x, ψ i⟫_ℝ) • ψ i) = A • x) :
    ∃ (u : Coordinates n) (hu : ⟪u, u⟫_ℝ = 1) (hpos : ∀ i, 0 < u i)
      (scale : ℝ) (Q : Hyperplane u →ₗ[ℝ] H),
      (∀ i, u i = (c i / s i) / Real.sqrt (∑ j, (c j / s j) ^ 2)) ∧
      scale = Real.sqrt A * Real.sqrt (∑ j, (c j / s j) ^ 2) ∧
      0 < scale ∧
      finrank ℝ (Hyperplane u) = n - 1 ∧
      AffineIndependent ℝ (liftVertex u hu hpos scale) ∧
      PositiveBarycentric (liftVertex u hu hpos scale) (fun i => u i ^ 2) ∧
      AcuteGram (liftVertex u hu hpos scale) ∧
      Coisometry Q ∧
      ∀ i, Q (liftVertex u hu hpos scale i) = (c i / u i ^ 2) • ψ i := by
  let a := Real.sqrt A
  have ha : 0 < a := Real.sqrt_pos.2 hA
  have ha_sq : a ^ 2 = A := Real.sq_sqrt hA.le
  let b : Fin n → ℝ := fun i => c i / s i
  have hb (i : Fin n) : 0 < b i := div_pos (hc i) (hs i)
  let L := Real.sqrt (∑ i, b i ^ 2)
  have hL : 0 < L := by
    apply Real.sqrt_pos.2
    exact sum_pos' (fun i _ => sq_nonneg (b i))
      ⟨⟨0, by omega⟩, mem_univ _, sq_pos_of_pos (hb ⟨0, by omega⟩)⟩
  have hL_sq : L ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (b i))
  let u : Coordinates n := WithLp.toLp 2 (fun i => b i / L)
  have hu_apply (i : Fin n) : u i = b i / L := rfl
  have hu_pos (i : Fin n) : 0 < u i := div_pos (hb i) hL
  have hu : ⟪u, u⟫_ℝ = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, hu_apply,
      ← pow_two, div_pow, ← sum_div, ← hL_sq]
    exact div_self (pow_ne_zero 2 hL.ne')
  let v : Fin n → H := fun i => (s i / a) • ψ i
  let T := synthesis v
  have hT : Coisometry T := by
    intro x
    rw [synthesis_apply]
    simp only [T, synthesis_adjoint_coord, v, real_inner_smul_right, smul_smul]
    have he (i : Fin n) :
        ((s i / a * ⟪x, ψ i⟫_ℝ) * (s i / a)) = A⁻¹ * (s i ^ 2 * ⟪x, ψ i⟫_ℝ) := by
      rw [← ha_sq]
      field_simp [ha.ne']
    simp only [he]
    simp_rw [← smul_smul A⁻¹]
    rw [← smul_sum, hframe, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  have hTu : T u = 0 := by
    rw [synthesis_apply]
    simp only [v, hu_apply, smul_smul]
    have he (i : Fin n) : b i / L * (s i / a) = (L * a)⁻¹ * c i := by
      dsimp [b]
      field_simp [(hs i).ne', ha.ne', hL.ne']
    simp only [he, ← smul_smul, ← smul_sum, hcl, smul_zero]
  let scale := a * L
  have hscale : 0 < scale := mul_pos ha hL
  obtain ⟨hind, hp, hg⟩ := canonical_simplex u hu hu_pos scale hscale
  refine ⟨u, hu, hu_pos, scale, T.comp (Hyperplane u).subtype,
    hu_apply, rfl, hscale, hyperplane_dimension u hu, hind, hp, hg,
    (restriction_coisometry hT hTu).2, ?_⟩
  intro i
  change T (scale • unitVertex u i) = _
  rw [unitVertex, map_smul, map_sub, map_smul, hTu, sub_zero, synthesis_single]
  change scale • (u i)⁻¹ • (s i / a) • ψ i = _
  simp only [smul_smul]
  congr 1
  simp only [scale, hu_apply, b]
  field_simp [(hc i).ne', (hs i).ne', hL.ne', ha.ne']

end Dilation

section Measurement

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem positiveBarycentric_interior [FiniteDimensional ℝ E] {R : Fin n → E}
    {p : Fin n → ℝ} (hn : 1 ≤ n) (ha : AffineIndependent ℝ R)
    (hd : finrank ℝ E = n - 1) (hp : PositiveBarycentric R p) :
    (0 : E) ∈ interior (convexHull ℝ (Set.range R)) := by
  have htop : affineSpan ℝ (Set.range R) = ⊤ := by
    apply ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp only [Fintype.card_fin, hd]
    omega
  let b : AffineBasis (Fin n) ℝ E := ⟨R, ha, htop⟩
  change (0 : E) ∈ interior (convexHull ℝ (Set.range b))
  rw [b.interior_convexHull]
  intro i
  have h0 : univ.affineCombination ℝ b p = 0 := by
    rw [univ.affineCombination_eq_linear_combination b p hp.sum_one]
    exact hp.center
  have hcoord := b.coord_apply_combination_of_mem (mem_univ i) hp.sum_one
  rw [h0] at hcoord
  rw [hcoord]
  exact hp.pos i

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ E]

private theorem coisometry_adjoint_isometry {Q : E →ₗ[ℝ] H} (hQ : Coisometry Q) :
    Isometry Q.adjoint := by
  let J := Q.adjoint.isometryOfInner fun x y => by
    rw [Q.adjoint_inner_left, hQ]
  exact J.isometry

private theorem coisometry_projection {Q : E →ₗ[ℝ] H} (hQ : Coisometry Q) :
    Q.adjoint.comp Q = (LinearMap.range Q.adjoint).starProjection.toLinearMap := by
  apply LinearMap.ext
  intro x
  change Q.adjoint (Q x) = (LinearMap.range Q.adjoint).starProjection x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨Q x, rfl⟩
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    rw [inner_sub_right, Q.adjoint_inner_left, Q.adjoint_inner_left, hQ, sub_self]

private theorem strict_of_gram_lift {ψ : Fin n → H} {c p : Fin n → ℝ} {R : Fin n → E}
    (hn : 1 ≤ n) (hc : ∀ i, 0 < c i) (hd : finrank ℝ E = n - 1)
    (hind : AffineIndependent ℝ R) (hp : PositiveBarycentric R p) (hg : AcuteGram R)
    {Q : E →ₗ[ℝ] H} (hQ : Coisometry Q)
    (himage : ∀ i, Q (R i) = (c i / p i) • ψ i) :
    StrictSTight ψ := by
  obtain ⟨σ, hσ, hg⟩ := hg
  have hcov := covariance_of_gram hn hind hd hp hg
  refine ⟨fun i => c i / Real.sqrt (p i), σ,
    fun i => div_pos (hc i) (Real.sqrt_pos.2 (hp.pos i)), hσ, ?_⟩
  intro x
  have h := congrArg (fun M : E →ₗ[ℝ] E => Q (M (Q.adjoint x))) hcov
  change Q (covariance R p (Q.adjoint x)) = Q (σ • Q.adjoint x) at h
  rw [covariance_apply, map_sum, map_smul, hQ x] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [map_smul, Q.adjoint_inner_left, himage i, real_inner_smul_right, smul_smul]
  congr 1
  rw [div_pow, Real.sq_sqrt (hp.pos i).le]
  field_simp [(hp.pos i).ne']

/-- The converse for a simplex in any finite-dimensional real inner product space. -/
private theorem strict_of_geometric_lift {ψ : Fin n → H} {c p : Fin n → ℝ} {R : Fin n → E}
    (hn : 2 ≤ n) (hc : ∀ i, 0 < c i) (hd : finrank ℝ E = n - 1)
    (hind : AffineIndependent ℝ R) (hp : PositiveBarycentric R p)
    (horth : AltitudesAtZero R) (hacute : AcuteAngles R)
    {Q : E →ₗ[ℝ] H} (hQ : Coisometry Q)
    (himage : ∀ i, Q (R i) = (c i / p i) • ψ i) :
    StrictSTight ψ :=
  strict_of_gram_lift (by omega) hc hd hind hp
    ((acuteGram_iff_geometry hn hind hp).2 ⟨horth, hacute⟩) hQ himage

/-- A labelled, full-dimensional acute orthocentric simplex and its coisometric image. -/
structure SimplexLift (ψ : Fin n → H) (c : Fin n → ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [innerProduct : InnerProductSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  dimension : finrank ℝ E = Fintype.card (Fin n) - 1
  R : Fin n → E
  independent : AffineIndependent ℝ R
  p : Fin n → ℝ
  barycentric : PositiveBarycentric R p
  origin_interior : (0 : E) ∈ interior (convexHull ℝ (Set.range R))
  gram : SignedGram R p
  orthocentre : AltitudesAtZero R
  acute : AcuteAngles R
  Q : E →ₗ[ℝ] H
  coisometry : Coisometry Q
  adjoint_isometry : Isometry Q.adjoint
  projection : Q.adjoint.comp Q = (LinearMap.range Q.adjoint).starProjection.toLinearMap
  image : ∀ i, Q (R i) = (c i / p i) • ψ i

attribute [instance] SimplexLift.normed SimplexLift.innerProduct SimplexLift.finiteDimensional

/-- The source's dual state body uses the lower bound (-1). -/
def DualStateBody (S : Set H) : Set H :=
  {y | ∀ x ∈ S, -1 ≤ ⟪y, x⟫_ℝ}

/-- A labelled measurement relative to the fixed Euclidean structure and state body. -/
structure Measurement (S : Set H) (ψ : Fin n → H) (c : Fin n → ℝ) : Prop where
  compact : IsCompact S
  convex : Convex ℝ S
  zero_interior : (0 : H) ∈ interior S
  dual : ∀ i, ψ i ∈ DualStateBody S
  positive : ∀ i, 0 < c i
  normalized : ∑ i, c i = 1
  closure : ∑ i, c i • ψ i = 0

/-- Bereza–Słomczyński–Szymusiak, arXiv:2608.00809v1, §8.4(i), issue #38446. -/
theorem nonminimal_strictSTightIC_iff_simplexLift (S : Set H) (ψ : Fin n → H)
    (c : Fin n → ℝ) (hm : Measurement S ψ c)
    (_hIC : Submodule.span ℝ (Set.range ψ) = ⊤) (hn : finrank ℝ H + 1 < n) :
    StrictSTight ψ ↔ Nonempty (SimplexLift ψ c) := by
  have htwo : 2 ≤ n := by omega
  constructor
  · rintro ⟨s, A, hs, hA, hframe⟩
    obtain ⟨u, hu, hpos, scale, Q, _, _, _, hd, hind, hp, hg, hQ, himage⟩ :=
      forward_canonical (by omega) hm.positive hm.closure hs hA hframe
    have hgeom := (acuteGram_iff_geometry htwo hind hp).1 hg
    exact ⟨{
      E := Hyperplane u
      dimension := by simpa only [Fintype.card_fin] using hd
      R := liftVertex u hu hpos scale
      independent := hind
      p := fun i => u i ^ 2
      barycentric := hp
      origin_interior := positiveBarycentric_interior (by omega) hind hd hp
      gram := signedGram_of_acuteGram hp hg
      orthocentre := hgeom.1
      acute := hgeom.2
      Q := Q
      coisometry := hQ
      adjoint_isometry := coisometry_adjoint_isometry hQ
      projection := coisometry_projection hQ
      image := himage }⟩
  · rintro ⟨L⟩
    exact strict_of_geometric_lift htwo hm.positive
      (by simpa only [Fintype.card_fin] using L.dimension) L.independent L.barycentric
      L.orthocentre L.acute L.coisometry L.image

end Measurement

end Bereza38446
