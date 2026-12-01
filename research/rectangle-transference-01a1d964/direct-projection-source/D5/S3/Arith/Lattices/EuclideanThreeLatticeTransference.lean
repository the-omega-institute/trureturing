/- GID: D5/S3/Arith/Lattices/EuclideanThreeLatticeTransference
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/EuclideanThreeLatticeTransference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Successive shortest-vector projection gives a squared three-dimensional dual covering bound of 37/36. -/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Project off a shortest vector twice, retaining the separation bound at each step.
The final image is generated over the integers by a shortest vector. Its
normalization gives a dual vector, and successive lifts give the covering bound.
The direct argument follows the supplied shortest-projection proof.
-/

open Module Set Metric
open scoped RealInnerProductSpace

namespace D5.S3.Arith.Lattices.EuclideanThreeLatticeTransference

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def projectOff (a : V) : V →ₗ[ℝ] V :=
  (ℝ ∙ a)ᗮ.starProjection.toLinearMap

private noncomputable def projected (L : Submodule ℤ V) (a : V) : Submodule ℤ V :=
  L.map ((projectOff a).restrictScalars ℤ)

private theorem span_projected_eq_map (L : Submodule ℤ V) (a : V) :
    Submodule.span ℝ (projected L a : Set V) =
      (Submodule.span ℝ (L : Set V)).map (projectOff a) := by
  rw [projected, Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.map_span]

private theorem span_projected (L : Submodule ℤ V) {a : V}
    (ha : a ∈ Submodule.span ℝ (L : Set V)) :
    Submodule.span ℝ (projected L a : Set V) =
      (ℝ ∙ a)ᗮ ⊓ Submodule.span ℝ (L : Set V) := by
  rw [span_projected_eq_map]
  have hline : (ℝ ∙ a) ≤ Submodule.span ℝ (L : Set V) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ha
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hsplit :
        (ℝ ∙ a).starProjection x + projectOff a x = x :=
      (ℝ ∙ a).starProjection_add_starProjection_orthogonal x
    have hsub : projectOff a x = x - (ℝ ∙ a).starProjection x :=
      eq_sub_of_add_eq ((add_comm _ _).trans hsplit)
    apply Submodule.mem_inf.mpr
    refine ⟨Submodule.starProjection_apply_mem (ℝ ∙ a)ᗮ x, ?_⟩
    rw [hsub]
    exact Submodule.sub_mem _ hx (hline (Submodule.starProjection_apply_mem (ℝ ∙ a) x))
  · intro y hy
    obtain ⟨hyOrthogonal, hySpan⟩ := Submodule.mem_inf.mp hy
    exact Submodule.mem_map.mpr ⟨y, hySpan, Submodule.starProjection_eq_self_iff.mpr hyOrthogonal⟩

private theorem finrank_span_projected (L : Submodule ℤ V) {a : V}
    (ha : a ∈ L) (ha0 : a ≠ 0) :
    1 + finrank ℝ (Submodule.span ℝ (projected L a : Set V)) =
      finrank ℝ (Submodule.span ℝ (L : Set V)) := by
  have haR : a ∈ Submodule.span ℝ (L : Set V) := Submodule.subset_span ha
  rw [span_projected L haR]
  have hline : (ℝ ∙ a) ≤ Submodule.span ℝ (L : Set V) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr haR
  simpa only [finrank_span_singleton ha0] using
    Submodule.finrank_add_inf_finrank_orthogonal hline

private theorem inner_projectOff {a y : V} (hy : y ∈ (ℝ ∙ a)ᗮ) (x : V) :
    inner ℝ y (projectOff a x) = inner ℝ y x := by
  change inner ℝ y ((ℝ ∙ a)ᗮ.starProjection x) = inner ℝ y x
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hy]

private theorem rounded_smul_sq_le (a : V) (t : ℝ) :
    ‖(t - (round t : ℝ)) • a‖ ^ 2 ≤ ‖a‖ ^ 2 / 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  calc
    _ ≤ ((1 : ℝ) / 2) ^ 2 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- Lift a point of the image and center the remaining error along the projection direction. -/
private theorem lift_projected (L : Submodule ℤ V) {a : V} (ha : a ∈ L)
    (x : V) {v : V} (hv : v ∈ projected L a) :
    ∃ z ∈ L, projectOff a z = v ∧
      ‖x - z‖ ^ 2 ≤ ‖projectOff a x - v‖ ^ 2 + ‖a‖ ^ 2 / 4 := by
  change v ∈ L.map ((projectOff a).restrictScalars ℤ) at hv
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hv
  change projectOff a w = v at hwv
  let t : ℝ := inner ℝ a (x - w) / ‖a‖ ^ 2
  let k : ℤ := round t
  have hzero : projectOff a a = 0 :=
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero a
  have hz : projectOff a (w + k • a) = v := by
    rw [map_add, map_zsmul, hwv, hzero, zsmul_zero, add_zero]
  refine ⟨w + k • a, L.add_mem hw (L.smul_mem k ha), hz, ?_⟩
  have hsplit : t • a + projectOff a (x - w) = x - w := by
    have h := (ℝ ∙ a).starProjection_add_starProjection_orthogonal (x - w)
    rw [Submodule.starProjection_singleton] at h
    exact h
  have herror : x - (w + k • a) =
      projectOff a (x - w) + (t - (k : ℝ)) • a := by
    calc
      x - (w + k • a) = (x - w) - k • a := by rw [sub_add_eq_sub_sub]
      _ = (t • a + projectOff a (x - w)) - k • a :=
        congrArg (fun u : V => u - k • a) hsplit.symm
      _ = _ := by
        rw [sub_smul, Int.cast_smul_eq_zsmul ℝ]
        abel
  have horth : inner ℝ (projectOff a (x - w)) ((t - (k : ℝ)) • a) = 0 := by
    have h : inner ℝ (projectOff a (x - w)) a = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (Submodule.starProjection_apply_mem (ℝ ∙ a)ᗮ (x - w))
    rw [real_inner_smul_right, h, mul_zero]
  rw [herror, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, map_sub, hwv]
  exact add_le_add_left (rounded_smul_sq_le a t) _

/-- The projected image has a uniform gap around zero whenever the direction is shortest. -/
private theorem projected_separation (L : Submodule ℤ V) {a : V} (ha : a ∈ L)
    (hmin : ∀ z ∈ L, z ≠ 0 → ‖a‖ ^ 2 ≤ ‖z‖ ^ 2)
    {u : V} (hu : u ∈ projected L a) (hu0 : u ≠ 0) :
    3 * ‖a‖ ^ 2 / 4 ≤ ‖u‖ ^ 2 := by
  change u ∈ L.map ((projectOff a).restrictScalars ℤ) at hu
  obtain ⟨x, hx, hxu⟩ := Submodule.mem_map.mp hu
  change projectOff a x = u at hxu
  obtain ⟨z, hz, hPz, hbound⟩ := lift_projected L ha x (v := 0) (projected L a).zero_mem
  have herr : x - z ≠ 0 := by
    intro he
    have he' := congrArg (projectOff a) he
    rw [map_sub, hxu, hPz, sub_zero, map_zero] at he'
    exact hu0 he'
  rw [hxu, sub_zero] at hbound
  linarith only [hbound, hmin (x - z) (L.sub_mem hx hz) herr]

private theorem discrete_projected (L : Submodule ℤ V) {a : V} (ha : a ∈ L) (ha0 : a ≠ 0)
    (hmin : ∀ z ∈ L, z ≠ 0 → ‖a‖ ^ 2 ≤ ‖z‖ ^ 2) :
    DiscreteTopology (projected L a) := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨ball 0 (‖a‖ / 2), isOpen_ball, ?_⟩
  ext u
  change (u : V) ∈ ball 0 (‖a‖ / 2) ↔ u ∈ ({0} : Set (projected L a))
  rw [mem_ball_zero_iff, Set.mem_singleton_iff]
  constructor
  · intro hu
    apply Subtype.ext
    change (u : V) = 0
    by_contra hu0
    have hsep := projected_separation L ha hmin u.property hu0
    have hsq := pow_le_pow_left₀ (norm_nonneg (u : V)) hu.le 2
    linarith only [hsep, hsq, sq_pos_of_pos hapos]
  · rintro rfl
    simpa using (half_pos hapos)

private theorem exists_shortest (L : Submodule ℤ V) [DiscreteTopology L]
    (hL : 0 < finrank ℝ (Submodule.span ℝ (L : Set V))) :
    ∃ a ∈ L, a ≠ 0 ∧ ∀ z ∈ L, z ≠ 0 → ‖a‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  classical
  have hne : L ≠ ⊥ := by
    intro hz
    have hs : Submodule.span ℝ (L : Set V) = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      intro z hzL
      change z ∈ L at hzL
      rw [hz] at hzL
      exact Submodule.mem_bot.mp hzL
    rw [hs, finrank_bot] at hL
    exact (lt_irrefl 0) hL
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let S : Set V := (closedBall 0 ‖u‖ ∩ (L : Set V)) \ {0}
  letI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  have hclosed : IsClosed (L : Set V) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hfinite : S.Finite :=
    (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
      hclosed).subset Set.diff_subset
  have huS : u ∈ S := ⟨⟨mem_closedBall_zero_iff.mpr le_rfl, hu⟩, by simpa using hu0⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S (fun z => ‖z‖ ^ 2) hfinite ⟨u, huS⟩
  refine ⟨a, ha.1.2, by simpa using ha.2, ?_⟩
  intro z hz hz0
  by_cases hball : z ∈ closedBall 0 ‖u‖
  · exact hmin z ⟨⟨hball, hz⟩, by simpa using hz0⟩
  · have hn : ‖u‖ ≤ ‖z‖ :=
      le_of_lt (lt_of_not_ge fun h => hball (mem_closedBall_zero_iff.mpr h))
    exact (hmin u huS).trans (pow_le_pow_left₀ (norm_nonneg u) hn 2)

private theorem exists_zsmul_of_shortest (L : Submodule ℤ V) {c : V} (hc : c ∈ L)
    (hc0 : c ≠ 0) (hmin : ∀ z ∈ L, z ≠ 0 → ‖c‖ ^ 2 ≤ ‖z‖ ^ 2)
    (hspan : Submodule.span ℝ (L : Set V) = ℝ ∙ c) {z : V} (hz : z ∈ L) :
    ∃ k : ℤ, k • c = z := by
  have hzR : z ∈ (ℝ ∙ c) := by
    rw [← hspan]
    exact Submodule.subset_span hz
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hzR
  let k : ℤ := round t
  refine ⟨k, ?_⟩
  suffices hzero : z - k • c = 0 by exact (sub_eq_zero.mp hzero).symm
  by_contra herr
  have hshort := hmin (z - k • c) (L.sub_mem hz (L.smul_mem k hc)) herr
  have herror : z - k • c = (t - (k : ℝ)) • c := by
    rw [sub_smul, Int.cast_smul_eq_zsmul ℝ, ht]
  rw [herror] at hshort
  linarith only [hshort, rounded_smul_sq_le c t, sq_pos_of_pos (norm_pos_iff.mpr hc0)]

end Projection

public section

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A lower bound on all nonzero dual lengths gives a squared Euclidean covering bound
of `37 / 36` in dimension three. -/
theorem exists_sub_norm_sq_mul_le (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] (d : ℝ) (hd : 0 < d)
    (hdual : ∀ y ∈ (innerₗ (EuclideanSpace ℝ (Fin 3))).dualSubmodule L,
      y ≠ 0 → d ≤ ‖y‖) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ v ∈ L, ‖x - v‖ ^ 2 * d ^ 2 ≤ 37 / 36 := by
  classical
  have hfull : Submodule.span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
  have hdim : finrank ℝ (Submodule.span ℝ (L : Set E)) = 3 := by
    rw [hfull, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨a, ha, ha0, hamin⟩ := exists_shortest L (by omega)
  let L₁ := projected L a
  letI : DiscreteTopology L₁ := discrete_projected L ha ha0 hamin
  have hadim : 1 + finrank ℝ (Submodule.span ℝ (L₁ : Set E)) = 3 :=
    (finrank_span_projected L ha ha0).trans hdim
  obtain ⟨b, hb, hb0, hbmin⟩ := exists_shortest L₁ (by omega)
  let L₂ := projected L₁ b
  letI : DiscreteTopology L₂ := discrete_projected L₁ hb hb0 hbmin
  have hbdim : 1 + finrank ℝ (Submodule.span ℝ (L₂ : Set E)) =
      finrank ℝ (Submodule.span ℝ (L₁ : Set E)) :=
    finrank_span_projected L₁ hb hb0
  have hcdim : finrank ℝ (Submodule.span ℝ (L₂ : Set E)) = 1 := by omega
  obtain ⟨c, hc, hc0, hcmin⟩ := exists_shortest L₂ (by omega)
  have hspan : Submodule.span ℝ (L₂ : Set E) = ℝ ∙ c :=
    eq_span_singleton_of_mem_of_finrank_eq_one hcdim (Submodule.subset_span hc) hc0
  have hc₁ : c ∈ (ℝ ∙ b)ᗮ ⊓ Submodule.span ℝ (L₁ : Set E) := by
    rw [← span_projected L₁ (Submodule.subset_span hb)]
    exact Submodule.subset_span hc
  have hspan₁ : Submodule.span ℝ (L₁ : Set E) = (ℝ ∙ a)ᗮ := by
    rw [L₁, span_projected L (Submodule.subset_span ha), hfull, inf_top_eq]
  have hca : c ∈ (ℝ ∙ a)ᗮ := by
    rw [← hspan₁]
    exact (Submodule.mem_inf.mp hc₁).2
  have hcb : c ∈ (ℝ ∙ b)ᗮ := (Submodule.mem_inf.mp hc₁).1
  have hba := projected_separation L ha hamin hb hb0
  have hcbound := projected_separation L₁ hb hbmin hc hc0
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  let y := (‖c‖ ^ 2)⁻¹ • c
  have hy0 : y ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero _ hcpos.ne')) hc0
  have hy : y ∈ (innerₗ E).dualSubmodule L := by
    intro z hz
    have hz₁ : projectOff a z ∈ L₁ :=
      Submodule.mem_map_of_mem (f := (projectOff a).restrictScalars ℤ) hz
    have hz₂ : projectOff b (projectOff a z) ∈ L₂ :=
      Submodule.mem_map_of_mem (f := (projectOff b).restrictScalars ℤ) hz₁
    obtain ⟨k, hk⟩ := exists_zsmul_of_shortest L₂ hc hc0 hcmin hspan hz₂
    refine Submodule.mem_one.mpr ⟨k, ?_⟩
    change (k : ℝ) = inner ℝ y z
    have hpair : inner ℝ c z = inner ℝ c (k • c) := by
      rw [hk, inner_projectOff hcb, inner_projectOff hca]
    rw [y, real_inner_smul_left, hpair, ← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hcpos.ne'] <;> ring
  have hynorm : ‖y‖ = 1 / ‖c‖ := by
    rw [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (‖c‖ ^ 2)⁻¹)]
    field_simp [hcpos.ne'] <;> ring
  have hdc : d * ‖c‖ ≤ 1 :=
    (le_div_iff₀ hcpos).mp (by simpa only [hynorm] using hdual y hy hy0)
  have hdcsq : ‖c‖ ^ 2 * d ^ 2 ≤ 1 := by
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hd.le hcpos.le) hdc 2]
  have hx₁ : projectOff a x ∈ Submodule.span ℝ (L₁ : Set E) := by
    rw [L₁, span_projected_eq_map]
    exact Submodule.mem_map_of_mem (by rw [hfull]; exact Submodule.mem_top)
  have hx₂ : projectOff b (projectOff a x) ∈ Submodule.span ℝ (L₂ : Set E) := by
    rw [L₂, span_projected_eq_map]
    exact Submodule.mem_map_of_mem hx₁
  rw [hspan] at hx₂
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx₂
  let k : ℤ := round t
  have hk : k • c ∈ L₂ := L₂.smul_mem k hc
  have hnear₂ : ‖projectOff b (projectOff a x) - k • c‖ ^ 2 ≤ ‖c‖ ^ 2 / 4 := by
    rw [← ht, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul]
    exact rounded_smul_sq_le c t
  obtain ⟨w, hw, _, hnear₁⟩ := lift_projected L₁ hb (projectOff a x) hk
  obtain ⟨v, hv, _, hnear₀⟩ := lift_projected L ha x hw
  refine ⟨v, hv, ?_⟩
  have hcover : ‖x - v‖ ^ 2 ≤ (37 / 36 : ℝ) * ‖c‖ ^ 2 := by
    linarith only [hba, hcbound, hnear₂, hnear₁, hnear₀]
  calc
    ‖x - v‖ ^ 2 * d ^ 2 ≤ ((37 / 36 : ℝ) * ‖c‖ ^ 2) * d ^ 2 :=
      mul_le_mul_of_nonneg_right hcover (sq_nonneg d)
    _ = (37 / 36 : ℝ) * (‖c‖ ^ 2 * d ^ 2) := by ring
    _ ≤ 37 / 36 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdcsq (by norm_num : 0 ≤ (37 / 36 : ℝ))

end

end D5.S3.Arith.Lattices.EuclideanThreeLatticeTransference
