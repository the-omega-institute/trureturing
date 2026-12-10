/- GID: D5/S3/HilbertOperators/CriticalRecordComplement
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/CriticalRecordComplement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A transported isometric complement with shrinking past record forces maximal earlier bulk compression unless it vanishes. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace D5.S3.HilbertOperators.CriticalRecordComplement

universe u

/-- Canonical Hilbert input of the bulk component. -/
@[expose] public noncomputable def bulkInjection (H K : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    H →ₗᵢ[ℂ] WithLp 2 (H × K) where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' := by
    intro x y
    apply WithLp.ofLp_injective 2
    simp
  map_smul' := by
    intro r x
    apply WithLp.ofLp_injective 2
    simp
  norm_map' := by
    intro x
    change ‖WithLp.toLp 2 (x,(0 : K))‖ = ‖x‖
    simp

/-- Full terminal map, earlier complements along a sequence, and
backward transport. The assumptions below identify the earlier record. -/
public structure Problem where
  H : Type u
  K : Type u
  I : Type u
  [addH : NormedAddCommGroup H]
  [addK : NormedAddCommGroup K]
  [addI : NormedAddCommGroup I]
  [innerH : InnerProductSpace ℂ H]
  [innerK : InnerProductSpace ℂ K]
  [innerI : InnerProductSpace ℂ I]
  [completeH : CompleteSpace H]
  [completeK : CompleteSpace K]
  [completeI : CompleteSpace I]
  C : I →ₗᵢ[ℂ] WithLp 2 (H × K)
  L : ℕ → ClosedSubmodule ℂ (WithLp 2 (H × K))
  P : ℕ → K →L[ℂ] K
  T : ℕ → WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

attribute [instance] Problem.addH Problem.addK Problem.addI Problem.innerH Problem.innerK Problem.innerI
  Problem.completeH Problem.completeK Problem.completeI

/-- Squared norm of the bulk projection into the earlier complementary space. -/
@[expose] public noncomputable def readout (p : Problem.{u}) (n : ℕ) : ℝ :=
  ‖(p.L n).toSubmodule.starProjection.comp (bulkInjection p.H p.K).toContinuousLinearMap‖^2

private theorem readout_bounds (p : Problem.{u}) (n : ℕ) : 0 ≤ readout p n ∧ readout p n ≤ 1 := by
  constructor
  · exact sq_nonneg _
  · have h : ‖(p.L n).toSubmodule.starProjection.comp
        (bulkInjection p.H p.K).toContinuousLinearMap‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      simp only [ContinuousLinearMap.comp_apply]
      exact ((p.L n).toSubmodule.norm_starProjection_apply_le
        (bulkInjection p.H p.K x)).trans_eq (by simp)
    dsimp only [readout]
    nlinarith [norm_nonneg ((p.L n).toSubmodule.starProjection.comp
      (bulkInjection p.H p.K).toContinuousLinearMap)]

private theorem bulk_bound (p : Problem.{u}) (n : ℕ) (z : WithLp 2 (p.H × p.K))
    (hz : z ∈ p.L n) :
    ‖z.fst‖^2 ≤ readout p n * ‖z‖^2 := by
  let j := bulkInjection p.H p.K
  let U := (p.L n).toSubmodule
  let B := U.starProjection.comp j.toContinuousLinearMap
  have hinner : ⟪j z.fst,z⟫_ℂ = ⟪B z.fst,z⟫_ℂ := by
    have h := U.starProjection_inner_eq_zero (j z.fst) z hz
    simpa only [B, inner_sub_left, sub_eq_zero, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] using h
  have hleft : ‖z.fst‖^2 ≤ ‖B z.fst‖ * ‖z‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (B z.fst) z
    rw [← hinner] at h
    simpa [j, bulkInjection, inner_self_eq_norm_sq_to_K] using h
  have hB := B.le_opNorm z.fst
  have hm := hleft.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  by_cases hzero : ‖z.fst‖ = 0
  · rw [hzero, zero_pow (by norm_num)]
    exact mul_nonneg (readout_bounds p n).1 (sq_nonneg _)
  · have hpos : 0 < ‖z.fst‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hbound : ‖z.fst‖ ≤ ‖B‖ * ‖z‖ := by
      apply le_of_mul_le_mul_left ?_ hpos
      nlinarith only [hm]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    simpa [readout, B, U, j, mul_pow] using hs

private theorem transport_energy (p : Problem.{u})
    (ht : ∀ n k, k ∈ (LinearMap.range p.C.toLinearMap)ᗮ →
      p.T n k ∈ p.L n ∧ ‖p.T n k‖ = ‖k‖ ∧ (p.T n k).snd = p.P n k.snd)
    (n : ℕ) (k : WithLp 2 (p.H × p.K))
    (hk : k ∈ (LinearMap.range p.C.toLinearMap)ᗮ) :
    ‖k‖^2 ≤ readout p n * ‖k‖^2 + ‖p.P n k.snd‖^2 := by
  obtain ⟨hmem,hnorm,hsnd⟩ := ht n k hk
  have h := bulk_bound p n (p.T n k) hmem
  rw [hnorm] at h
  have hs := WithLp.prod_norm_sq_eq_of_L2 (p.T n k)
  rw [hnorm, hsnd] at hs
  linarith

private theorem norm_defect (p : Problem.{u}) (x : WithLp 2 (p.H × p.K)) :
    ‖(LinearMap.range p.C.toLinearMap)ᗮ.starProjection x‖^2 =
      ‖x‖^2 - ‖p.C.toContinuousLinearMap.adjoint x‖^2 := by
  let C := p.C.toContinuousLinearMap
  let R := LinearMap.range p.C.toLinearMap
  let y := p.C (C.adjoint x)
  let k := x-y
  have hy : y ∈ R := ⟨C.adjoint x,rfl⟩
  have hk : k ∈ Rᗮ := by
    apply (R.mem_orthogonal k).mpr
    intro z hz
    obtain ⟨v,rfl⟩ := hz
    change ⟪p.C v,x-y⟫_ℂ = 0
    rw [inner_sub_right, show ⟪p.C v,y⟫_ℂ = ⟪v,C.adjoint x⟫_ℂ from p.C.inner_map_map _ _]
    change ⟪C v,x⟫_ℂ - ⟪v,C.adjoint x⟫_ℂ = 0
    rw [← C.adjoint_inner_right, sub_self]
  have hproj : Rᗮ.starProjection x = k := by
    apply Rᗮ.eq_starProjection_of_mem_orthogonal hk
    have hxy : x-k = y := by dsimp [k]; abel
    rw [hxy]
    exact R.le_orthogonal_orthogonal hy
  have horth : ⟪y,k⟫_ℂ = 0 := (R.mem_orthogonal k).mp hk y hy
  have hns := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y k horth
  have hsum : y+k=x := by dsimp [k]; abel
  rw [hsum, show ‖y‖ = ‖C.adjoint x‖ from p.C.norm_map _] at hns
  change ‖Rᗮ.starProjection x‖^2 = _
  rw [hproj]
  linarith

private theorem forced_full_compression (p : Problem.{u})
    (ht : ∀ n k, k ∈ (LinearMap.range p.C.toLinearMap)ᗮ →
      p.T n k ∈ p.L n ∧ ‖p.T n k‖ = ‖k‖ ∧ (p.T n k).snd = p.P n k.snd)
    (hp : ∀ r : p.K, Tendsto (fun n => p.P n r) atTop (𝓝 0))
    (k : WithLp 2 (p.H × p.K))
    (hk : k ∈ (LinearMap.range p.C.toLinearMap)ᗮ) (hnz : k ≠ 0) :
    Tendsto (readout p) atTop (𝓝 1) := by
  have hnorm : 0 < ‖k‖^2 := pow_pos (norm_pos_iff.mpr hnz) _
  have hb n : 0 ≤ 1-readout p n := by linarith [(readout_bounds p n).2]
  have hle n : 1-readout p n ≤ ‖p.P n k.snd‖^2/‖k‖^2 := by
    apply (le_div_iff₀ hnorm).mpr
    nlinarith [transport_energy p ht n k hk]
  have htend : Tendsto (fun n => ‖p.P n k.snd‖^2/‖k‖^2) atTop (𝓝 0) := by
    simpa using (((hp k.snd).norm.pow 2).div_const (‖k‖^2))
  have h := squeeze_zero hb hle htend
  have hresult := h.const_sub 1
  convert hresult using 1
  · funext n; ring
  · norm_num

/-- The exact transport of terminal complement vectors to earlier times,
with strong disappearance of the past record restrictions. -/
public structure TransportHypotheses (p : Problem.{u}) : Prop where
  transport : ∀ n k, k ∈ (LinearMap.range p.C.toLinearMap)ᗮ →
    p.T n k ∈ p.L n ∧ ‖p.T n k‖ = ‖k‖ ∧ (p.T n k).snd = p.P n k.snd
  pastVanishes : ∀ r : p.K, Tendsto (fun n => p.P n r) atTop (𝓝 0)

/-- Quantitative bound and closure criterion for the earlier bulk
compression, together with the terminal squared norm defect. -/
public structure CompressionLaw (p : Problem.{u}) (q : ℕ → ℝ) : Prop where
  bounds : ∀ n, 0 ≤ q n ∧ q n ≤ 1
  transported : ∀ n k, k ∈ (LinearMap.range p.C.toLinearMap)ᗮ →
    ‖k‖^2 ≤ q n * ‖k‖^2 + ‖p.P n k.snd‖^2
  fullCompression : ∀ k, k ∈ (LinearMap.range p.C.toLinearMap)ᗮ → k ≠ 0 →
    Tendsto q atTop (𝓝 1)
  surjectivity : (∃ ε > 0, ∃ᶠ n in atTop, q n ≤ 1-ε) → Function.Surjective p.C
  normDefect : ∀ x : WithLp 2 (p.H × p.K),
    ‖(LinearMap.range p.C.toLinearMap)ᗮ.starProjection x‖^2 =
      ‖x‖^2 - ‖p.C.toContinuousLinearMap.adjoint x‖^2

/-- The transported complement estimate, closure criterion and actual
terminal norm defect. A nonzero terminal complement forces full bulk
compression at the earlier sequence. -/
public theorem critical_record_complement :
    ∀ p : Problem.{u},
      let observe : ℕ → ℝ := readout p
      TransportHypotheses p → CompressionLaw p observe := by
  intro p observe h
  obtain ⟨ht,hp⟩ := h
  dsimp only [observe]
  refine ⟨readout_bounds p, transport_energy p ht, forced_full_compression p ht hp, ?_, norm_defect p⟩
  rintro ⟨ε,hε,hfreq⟩ x
  let k := x-p.C (p.C.toContinuousLinearMap.adjoint x)
  have hk : k ∈ (LinearMap.range p.C.toLinearMap)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    change ⟪p.C v,x-p.C (p.C.toContinuousLinearMap.adjoint x)⟫_ℂ = 0
    rw [inner_sub_right, p.C.inner_map_map, p.C.toContinuousLinearMap.adjoint_inner_right]
    exact sub_self _
  have hzero : k = 0 := by
    by_contra hnz
    have h := forced_full_compression p ht hp k hk hnz
    have hevent : ∀ᶠ n in atTop, 1-ε < readout p n :=
      (tendsto_order.mp h).1 (1-ε) (by linarith)
    obtain ⟨n,hn1,hn2⟩ := (hfreq.and_eventually hevent).exists
    exact (not_lt_of_ge hn1) hn2
  exact ⟨p.C.toContinuousLinearMap.adjoint x,(sub_eq_zero.mp hzero).symm⟩

end D5.S3.HilbertOperators.CriticalRecordComplement
