/- GID: D5/S3/Analysis/CompactModulus/Reflexivity
   generality: G
   mirror-B: D5/B/S3/Analysis/CompactModulus/Reflexivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The universal compact modulus property forces surjectivity into the bidual. -/

module

public import D5.S3.Analysis.CompactModulus.Obstruction
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Necessity of reflexivity

Finite-coordinate separation and Hahn–Banach extensions construct the triangular
array. Banach–Alaoglu then gives a weak-star cluster point detecting the only
possible zeros of the scalar denominator.
-/

public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Analysis.CompactModulus

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "J" => NormedSpace.inclusionInDoubleDual ℝ X

private theorem finite_coordinates {n : ℕ} (f : Fin n → StrongDual ℝ X)
    (z : StrongDual ℝ (StrongDual ℝ X)) (hz : ‖z‖ ≤ 1) (δ : ℝ)
    (hf : ∀ i, δ < z (f i)) :
    ∃ x, ‖x‖ ≤ 1 ∧ ∀ i, δ < f i x := by
  let T : X →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi f
  let b : Fin n → ℝ := fun i => z (f i)
  let S := T '' Metric.closedBall (0 : X) 1
  have hcl : b ∈ closure S := by
    by_contra hb
    have hconv : Convex ℝ (closure S) :=
      ((convex_closedBall (0 : X) 1).linear_image T.toLinearMap).closure
    obtain ⟨l, r, hl, hr⟩ := geometric_hahn_banach_closed_point hconv isClosed_closure hb
    let a : Fin n → ℝ := fun i => l (Pi.single i 1)
    have hl_sum (v : Fin n → ℝ) : l v = ∑ i, a i * v i := by
      nth_rw 1 [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => ℝ) l v]
      apply Finset.sum_congr rfl
      intro i _
      change l (Pi.single i (v i)) = _
      have hs : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
        simpa using (Pi.single_smul' i (v i) (1 : ℝ))
      rw [hs, map_smul, smul_eq_mul, mul_comm]
    have hz_l : z (l.comp T) = l b := by
      have he : l.comp T = ∑ i, a i • f i := by
        ext x
        change l (T x) = _
        rw [hl_sum (T x)]
        simp [T, smul_eq_mul]
      rw [he, map_sum, hl_sum]
      simp [map_smul, smul_eq_mul, b]
    have hball (x : X) (hx : ‖x‖ ≤ 1) : l (T x) < r :=
      hl _ (subset_closure ⟨x, by simpa using hx, rfl⟩)
    have hr0 : 0 ≤ r := by
      have h := hball 0 (by simp)
      simpa using h.le
    have hnorm : ‖l.comp T‖ ≤ r := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hr0
      intro x hx
      have h₁ := hball x hx.le
      have h₂ := hball (-x) (by simpa using hx.le)
      rw [map_neg, map_neg] at h₂
      change ‖l (T x)‖ ≤ r
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, h₁.le⟩
    have h : z (l.comp T) ≤ ‖l.comp T‖ :=
      (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact (z.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hz))
    exact (not_lt_of_ge (h.trans hnorm)) (hz_l.symm ▸ hr)
  let U : Set (Fin n → ℝ) := {v | ∀ i, δ < v i}
  have hU : IsOpen U := by
    have hUeq : U = ⋂ i : Fin n, (fun v : Fin n → ℝ => v i) ⁻¹' Ioi δ := by
      ext v
      simp [U]
    rw [hUeq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  obtain ⟨_, hTx, ⟨x, hx, rfl⟩⟩ := mem_closure_iff_nhds.mp hcl U (hU.mem_nhds hf)
  exact ⟨x, by simpa using hx, hTx⟩

private theorem annihilating_functional {n : ℕ} (v : Fin n → X)
    (z : StrongDual ℝ (StrongDual ℝ X)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x, δ < ‖z - J x‖) :
    ∃ l : StrongDual ℝ X, ‖l‖ ≤ 1 ∧ δ < z l ∧ ∀ i, l (v i) = 0 := by
  let T : StrongDual ℝ X →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (J (v i)).toLinearMap
  let Y := LinearMap.ker T
  let zY : StrongDual ℝ Y := z.comp Y.subtypeL
  obtain ⟨h, hh, hhNorm⟩ := exists_extension_norm_eq Y zY
  have hker : (z - h).toLinearMap ∈ Y.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro l hl
    have he := hh ⟨l, hl⟩
    change h l = z l at he
    change z l - h l = 0
    rw [he, sub_self]
  have hrange : (z - h).toLinearMap ∈ LinearMap.range T.dualMap := by
    rwa [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  obtain ⟨a, ha⟩ := hrange
  let x := ∑ i, a (Pi.single i 1) • v i
  have hrep : z - h = J x := by
    ext l
    have ha' := LinearMap.congr_fun ha l
    change a (T l) = (z - h) l at ha'
    rw [← ha', NormedSpace.dual_def, show x = ∑ i, a (Pi.single i 1) • v i from rfl, map_sum]
    nth_rw 1 [← Finset.univ_sum_single (T l)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a (Pi.single i (l (v i))) = l (a (Pi.single i 1) • v i)
    have hs : Pi.single i (l (v i)) = l (v i) • Pi.single i (1 : ℝ) := by
      simpa using (Pi.single_smul' i (l (v i)) (1 : ℝ))
    rw [hs, map_smul, map_smul]
    simp [smul_eq_mul, mul_comm]
  have hlarge : δ < ‖zY‖ := by
    have he : h = z - J x := by rw [← hrep]; abel
    rw [← hhNorm, he]
    exact hsep x
  have hex : ∃ l : Y, ‖l‖ ≤ 1 ∧ δ < zY l := by
    by_contra! hn
    apply (not_le_of_gt hlarge)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le
    intro l hl
    have h₁ := hn l hl.le
    have h₂ := hn (-l) (by simpa using hl.le)
    rw [map_neg] at h₂
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, h₁⟩
  obtain ⟨l, hl, hzl⟩ := hex
  exact ⟨l, hl, hzl, fun i => congr_fun (LinearMap.mem_ker.mp l.property) i⟩

private structure Prefix (z : StrongDual ℝ (StrongDual ℝ X)) (δ : ℝ) (n : ℕ) where
  vectors : Fin n → X
  functionals : Fin n → StrongDual ℝ X
  unitVectors : ∀ i, ‖vectors i‖ ≤ 1
  unitFunctionals : ∀ i, ‖functionals i‖ ≤ 1
  large : ∀ i, δ < z (functionals i)
  lower : ∀ i j, i ≤ j → δ ≤ functionals i (vectors j)
  upper : ∀ i j, j < i → functionals i (vectors j) = 0

private theorem build_array (z : StrongDual ℝ (StrongDual ℝ X)) (hz : ‖z‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ x, δ < ‖z - J x‖) :
    ∃ (u : ℕ → X) (f : ℕ → StrongDual ℝ X), (∀ m, ‖u m‖ ≤ 1) ∧
      (∀ j, ‖f j‖ ≤ 1) ∧ (∀ m j, j ≤ m → δ ≤ f j (u m)) ∧
      (∀ m j, m < j → f j (u m) = 0) := by
  have step (i : ℕ) (p : Prefix z δ i) :
      ∃ q : Prefix z δ (i + 1), (∀ j : Fin i, q.vectors j.castSucc = p.vectors j) ∧
        (∀ j : Fin i, q.functionals j.castSucc = p.functionals j) := by
    obtain ⟨l, hl, hzl, hvanish⟩ := annihilating_functional p.vectors z δ hδ hsep
    let F : Fin (i + 1) → StrongDual ℝ X := Fin.snoc p.functionals l
    have hF : ∀ j, δ < z (F j) := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [F] using hzl
      · simpa [F] using p.large k
    obtain ⟨x, hx, hFx⟩ := finite_coordinates F z hz δ hF
    refine ⟨⟨Fin.snoc p.vectors x, F, ?_, ?_, hF, ?_, ?_⟩, by simp, by simp [F]⟩
    · intro j
      refine Fin.lastCases (by simpa) (fun k => by simpa using p.unitVectors k) j
    · intro j
      refine Fin.lastCases (by simpa [F]) (fun k => by simpa [F] using p.unitFunctionals k) j
    · intro j k
      refine Fin.lastCases (fun _ => by simpa using (hFx j).le) (fun k' hj => ?_) k
      refine Fin.lastCases (fun hj' => ?_) (fun j' hj' => ?_) j hj
      · exact ((not_le_of_gt (Fin.castSucc_lt_last k')) hj').elim
      · simpa [F] using p.lower j' k' (Fin.castSucc_le_castSucc_iff.mp hj')
    · intro j k
      refine Fin.lastCases (fun hk => ?_) (fun k' hk => ?_) k
      · exact ((not_lt_of_ge (Fin.le_last j)) hk).elim
      refine Fin.lastCases (fun _ => by simpa [F] using hvanish k') (fun j' hk' => ?_) j hk
      simpa [F] using p.upper j' k' (Fin.castSucc_lt_castSucc_iff.mp hk')
  let base : Prefix z δ 0 :=
    ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  let p : ∀ n, Prefix z δ n := Nat.rec base fun n prev => (step n prev).choose
  have hstable (m n : ℕ) (hmn : m ≤ n) (j : Fin m) :
      (p n).vectors (j.castLE hmn) = (p m).vectors j ∧
        (p n).functionals (j.castLE hmn) = (p m).functionals j := by
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ n h ih =>
      have hs := (step n (p n)).choose_spec
      exact ⟨(hs.1 (j.castLE h)).trans ih.1, (hs.2 (j.castLE h)).trans ih.2⟩
  let u := fun m => (p (m + 1)).vectors (Fin.last m)
  let f := fun j => (p (j + 1)).functionals (Fin.last j)
  refine ⟨u, f, fun m => (p (m + 1)).unitVectors _, fun j => (p (j + 1)).unitFunctionals _, ?_, ?_⟩
  · intro m j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_succ hj
    rw [show f j = (p (m + 1)).functionals ((Fin.last j).castLE hj') from
      (hstable _ _ hj' _).2.symm]
    exact (p (m + 1)).lower _ _ hj
  · intro m j hm
    have hm' : m + 1 ≤ j + 1 := Nat.succ_le_succ hm.le
    rw [show u m = (p (j + 1)).vectors ((Fin.last m).castLE hm') from
      (hstable _ _ hm' _).1.symm]
    exact (p (j + 1)).upper _ _ hm

private theorem cluster_detector {δ : ℝ} (hδ : 0 < δ) (u : ℕ → X)
    (f : ℕ → StrongDual ℝ X) (hf : ∀ j, ‖f j‖ ≤ 1)
    (htail : ∀ m j, m < j → f j (u m) = 0) :
    ∃ g : StrongDual ℝ X, (∀ m, g (u m) = 0) ∧ ∀ x, g x = 0 → ∃ j, f j x < δ := by
  let F : ℕ → WeakDual ℝ X := fun j => StrongDual.toWeakDual (f j)
  obtain ⟨g, _, hg⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1).exists_mapClusterPt
    (u := F) (f := atTop) (by
      rw [map_le_iff_le_comap, comap_principal, le_principal_iff]
      exact Eventually.of_forall fun j => by
        change f j ∈ Metric.closedBall 0 1
        simpa using hf j)
  refine ⟨WeakDual.toStrongDual g, ?_, ?_⟩
  · intro m
    by_contra h
    have hn : {l : WeakDual ℝ X | l (u m) ≠ 0} ∈ 𝓝 g :=
      ((isClosed_singleton.preimage (WeakDual.eval_continuous (u m))).isOpen_compl).mem_nhds h
    have hh := (mapClusterPt_iff_frequently.mp hg _ hn).and_eventually (eventually_gt_atTop m)
    obtain ⟨j, hj, hjm⟩ := hh.exists
    exact hj (htail m j hjm)
  · intro x hx
    by_contra! hn
    have ho : {l : WeakDual ℝ X | l x < δ} ∈ 𝓝 g :=
      (isOpen_Iio.preimage (WeakDual.eval_continuous x)).mem_nhds
        (show WeakDual.toStrongDual g x < δ from hx ▸ hδ)
    obtain ⟨j, hj⟩ := (mapClusterPt_iff_frequently.mp hg _ ho).exists
    exact (not_lt_of_ge (hn j)) hj

/-- Every real Banach space satisfying Problem 1's universal compact-modulus property
is reflexive, expressed as surjectivity of the canonical map into its continuous bidual. -/
theorem surjective_inclusion_of_universal [CompleteSpace X] (h : UniversalCompactModulus X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  by_contra hn
  change ¬ ∀ z, ∃ x, J x = z at hn
  push Not at hn
  obtain ⟨z₀, hz₀⟩ := hn
  let i : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    NormedSpace.inclusionInDoubleDualLi ℝ
  have hclosed : IsClosed (range J) := i.isometry.isClosedEmbedding.isClosed_range
  have hz₀' : z₀ ∉ range J := fun ⟨x, hx⟩ => hz₀ x hx
  have hzNonzero : z₀ ≠ 0 := by
    intro hz
    exact hz₀' ⟨0, by simp [hz]⟩
  let z := ‖z₀‖⁻¹ • z₀
  have hz : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hzNonzero)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzNonzero)]
  have hzout : z ∉ range J := by
    rintro ⟨x, hx⟩
    apply hz₀'
    refine ⟨‖z₀‖ • x, ?_⟩
    rw [map_smul, hx]
    simp [z, smul_smul, norm_ne_zero_iff.mpr hzNonzero]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hzout
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsep (x : X) : δ < ‖z - J x‖ := by
    have h : ε ≤ dist (J x) z := by
      by_contra! hlt
      exact hball hlt ⟨x, rfl⟩
    rw [dist_comm, dist_eq_norm] at h
    exact (half_lt_self hε).trans_le h
  obtain ⟨u, f, hu, hf, hp, ht⟩ := build_array z hz.le δ hδ hsep
  obtain ⟨g, hg, hd⟩ := cluster_detector hδ u f hf ht
  have hc := triangular_obstruction hδ f g u hu hg hp ht hd
  exact not_universal_of_no_unit_ball_estimate hc.2.1 hc.2.2 h

end

end D5.S3.Analysis.CompactModulus
