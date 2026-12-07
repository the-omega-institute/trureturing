/- GID: D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [huberkoenigtomamichel2020dobrushin, oleyniketal2024signalstates]
   utility: none
   digest: Sharp output distances at fixed input distance and pair-average excitation. -/

import D5.S3.QuantumChannels.ContractionGeometry.NorthPoleBallCriterion
import D5.S3.Quantum.Information.ActualQubitChordObstruction
import D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic

/-! # Exact amplitude-damping distance interval under a pair-average excitation cap -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval

open D5.S3.QuantumChannels.AmplitudeDampingContraction (dampedAxis)
open D5.S3.QuantumChannels.ContractionGeometry.NorthPoleBallCriterion
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch blochMatrix blochMatrix_trace
  bloch_blochMatrix bloch_geometry_of_isHermitian norm_bloch_le_trace_of_posSemidef)
open D5.S3.Quantum.Information.ActualQubitChordObstruction (det_bloch)
open D5.S3.Quantum.Recovery.PetzQubitFlagPooling (traceless_traceNorm)
open scoped CStarAlgebra MatrixOrder ComplexOrder

noncomputable section

/-- The maximal absolute axial half-chord at distance `d` and midpoint height at least `c`.
Only evaluated as a boundary on the feasible domain. -/
def axialLimit (d c : ℝ) : ℝ :=
  if c ≤ 1 - d then d
  else if c ≤ 1 - d ^ 2 then 1 - c
  else d * Real.sqrt (1 - c ^ 2 / (1 - d ^ 2))

/-- Output distance for an input half-chord of length `d` and axial magnitude `t`. -/
def chordOutput (a d t : ℝ) : ℝ :=
  Real.sqrt (a * d ^ 2 - a * (1 - a) * t ^ 2)

private abbrev Vec := Fin 3 → ℝ
private def sq (v : Vec) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
private def dot (m v : Vec) : ℝ := m 0 * v 0 + m 1 * v 1 + m 2 * v 2

private theorem lens_squares (m v : Vec) :
    sq (m + v) = sq m + sq v + 2 * dot m v ∧
    sq (m - v) = sq m + sq v - 2 * dot m v := by
  constructor <;> simp only [sq, dot, Pi.add_apply, Pi.sub_apply] <;> ring

private theorem sq_nonneg' (v : Vec) : 0 ≤ sq v := by
  unfold sq
  positivity

/-- The low-tilt support certificate uses a perpendicular sphere witness `w`.
The vector `w + βv` is axial with `0 ≤ β ≤ 1`, so the two endpoint inequalities
bound its pairing with any feasible midpoint. -/
private theorem low_tilt (v : Vec) {d t c : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (ht0 : 0 ≤ t) (ht : t ≤ d ^ 2) (hv : sq v = d ^ 2) (hz : v 2 = t)
    (hc : 0 ≤ c) :
    (∃ m : Vec, c ≤ m 2 ∧ sq (m + v) ≤ 1 ∧ sq (m - v) ≤ 1) ↔
      c ^ 2 * d ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
  have hds : d ^ 2 < d := by nlinarith [mul_pos hd (sub_pos.mpr hd1)]
  have hr : 0 < d ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (show 0 < d - t by linarith) (show 0 < d + t by linarith)]
  have hR : 0 < 1 - d ^ 2 := by linarith
  let K := d ^ 2 * (d ^ 2 - t ^ 2)
  have hK : 0 < K := mul_pos (sq_pos_of_pos hd) hr
  let b := Real.sqrt ((1 - d ^ 2) / K)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hR hK)
  have hbs : b ^ 2 * K = 1 - d ^ 2 := by
    dsimp [b]
    rw [Real.sq_sqrt (div_pos hR hK).le, div_mul_cancel₀ _ hK.ne']
  let β := b * t
  have hβ0 : 0 ≤ β := mul_nonneg hb.le ht0
  have hβ1 : β ≤ 1 := by
    have hdiff : 0 ≤ K - (1 - d ^ 2) * t ^ 2 := by
      dsimp [K]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ d ^ 2 + t by positivity)]
    have hmul : β ^ 2 * K ≤ 1 * K := by
      calc
        β ^ 2 * K = (b ^ 2 * K) * t ^ 2 := by dsimp [β]; ring
        _ ≤ 1 * K := by rw [hbs]; linarith
    nlinarith [(mul_le_mul_iff_of_pos_right hK).mp hmul]
  let w : Vec := ![-β * v 0, -β * v 1, b * (d ^ 2 - t ^ 2)]
  have hvxy : v 0 ^ 2 + v 1 ^ 2 = d ^ 2 - t ^ 2 := by
    simpa only [sq, hz, eq_sub_iff_add_eq] using hv
  have hw : sq w = 1 - d ^ 2 := by
    rw [← hbs]
    change (-β * v 0) ^ 2 + (-β * v 1) ^ 2 + (b * (d ^ 2 - t ^ 2)) ^ 2 = b ^ 2 * K
    dsimp [β, K]
    linear_combination (b ^ 2 * t ^ 2) * hvxy
  have hperp : dot w v = 0 := by
    change -β * v 0 * v 0 + -β * v 1 * v 1 + b * (d ^ 2 - t ^ 2) * v 2 = 0
    rw [hz]
    dsimp [β]
    linear_combination (-b * t) * hvxy
  have hw0 : 0 ≤ w 2 := mul_nonneg hb.le hr.le
  have hheight : (w 2) ^ 2 * d ^ 2 = (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
    rw [← hbs]
    change (b * (d ^ 2 - t ^ 2)) ^ 2 * d ^ 2 = b ^ 2 * K * (d ^ 2 - t ^ 2)
    dsimp [K]
    ring
  have hcompare : c ≤ w 2 ↔ c ^ 2 * d ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
    rw [← hheight, mul_le_mul_iff_of_pos_right (sq_pos_of_pos hd), sq_le_sq₀ hc hw0]
  refine ⟨fun ⟨m, hm, hplus, hminus⟩ => hcompare.mp (hm.trans ?_), fun h => ?_⟩
  · rw [(lens_squares m v).1, hv] at hplus
    rw [(lens_squares m v).2, hv] at hminus
    have hbnd : sq m + 2 * β * dot m v ≤ 1 - d ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hβ1) (sub_nonneg.mpr hminus),
        mul_nonneg (show 0 ≤ 1 + β by positivity) (sub_nonneg.mpr hplus)]
    have hsq := sq_nonneg' (m - w)
    rw [(lens_squares m w).2, hw] at hsq
    have hpair : dot m w + β * dot m v = b * d ^ 2 * m 2 := by
      change m 0 * (-β * v 0) + m 1 * (-β * v 1) + m 2 * (b * (d ^ 2 - t ^ 2)) +
        β * (m 0 * v 0 + m 1 * v 1 + m 2 * v 2) = _
      rw [hz]
      dsimp [β]
      ring
    have heq : b * d ^ 2 * w 2 = 1 - d ^ 2 := by
      rw [← hbs]
      change b * d ^ 2 * (b * (d ^ 2 - t ^ 2)) = b ^ 2 * K
      dsimp [K]
      ring
    apply (mul_le_mul_iff_of_pos_left (mul_pos hb (sq_pos_of_pos hd))).mp
    rw [heq]
    linarith only [hsq, hbnd, hpair]
  · exact ⟨w, hcompare.mpr h, by rw [(lens_squares w v).1, hw, hv, hperp]; ring_nf; norm_num,
      by rw [(lens_squares w v).2, hw, hv, hperp]; ring_nf; norm_num⟩

private theorem axialLimit_bounds {d c : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : d ^ 2 + c ^ 2 ≤ 1) :
    0 ≤ axialLimit d c ∧ axialLimit d c ≤ d := by
  have hd1 : d ≤ 1 := by nlinarith
  have hd2 : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
  unfold axialLimit
  split_ifs with h₁ h₂
  · exact ⟨hd, le_rfl⟩
  · constructor
    · nlinarith [sq_nonneg d]
    · linarith
  · have hR : 0 < 1 - d ^ 2 := by
      by_contra! h
      have : d = 1 := by nlinarith
      have : c = 0 := by rw [this] at hf; nlinarith
      linarith
    refine ⟨by positivity, ?_⟩
    have hs : Real.sqrt (1 - c ^ 2 / (1 - d ^ 2)) ≤ 1 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by
        nlinarith [div_nonneg (sq_nonneg c) hR.le]⟩
    simpa using mul_le_mul_of_nonneg_left hs hd

private theorem axial_iff {d c t : ℝ} (hc : 0 ≤ c) :
    (∃ m v : Vec, sq v = d ^ 2 ∧ v 2 = t ∧ 0 ≤ d ∧ 0 ≤ t ∧ c ≤ m 2 ∧
      sq (m + v) ≤ 1 ∧ sq (m - v) ≤ 1) ↔
      0 ≤ d ∧ d ^ 2 + c ^ 2 ≤ 1 ∧ 0 ≤ t ∧ t ≤ axialLimit d c := by
  have region {m v : Vec} (hv : sq v = d ^ 2) (hz : v 2 = t) (hm : c ≤ m 2)
      (hp : sq (m + v) ≤ 1) (hn : sq (m - v) ≤ 1) :
      d ^ 2 + c ^ 2 ≤ 1 ∧ t ^ 2 ≤ d ^ 2 ∧ c ≤ 1 - t := by
    rw [(lens_squares m v).1, hv] at hp
    rw [(lens_squares m v).2, hv] at hn
    have hcs := (sq_le_sq₀ hc (hc.trans hm)).2 hm
    have hzsq : (m 2 + t) ^ 2 ≤ 1 := by
      have he := (lens_squares m v).1
      rw [hv] at he
      have hball := he.trans_le hp
      simp only [sq, Pi.add_apply, hz] at hball
      nlinarith only [hball, sq_nonneg (m 0 + v 0), sq_nonneg (m 1 + v 1)]
    rw [sq, hz] at hv
    exact ⟨by unfold sq at hp hn; nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)],
      by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)], by nlinarith⟩
  have cut (hd : 0 ≤ d) (hf : d ^ 2 + c ^ 2 ≤ 1) (ht : 0 ≤ t)
      (hc2 : ¬ c ≤ 1 - d ^ 2) :
      t ≤ d * Real.sqrt (1 - c ^ 2 / (1 - d ^ 2)) ↔
        c ^ 2 * d ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
    have hR : 0 < 1 - d ^ 2 := by
      by_contra! h
      have : c = 0 := by nlinarith
      have : d ^ 2 = 1 := by nlinarith
      linarith
    have hn : 0 ≤ 1 - c ^ 2 / (1 - d ^ 2) :=
      sub_nonneg.mpr ((div_le_iff₀ hR).2 (by linarith))
    rw [← sq_le_sq₀ ht (by positivity : 0 ≤ d * Real.sqrt _),
      mul_pow, Real.sq_sqrt hn]
    have he := div_mul_cancel₀ (c ^ 2) hR.ne'
    have he' := congrArg (fun x : ℝ => d ^ 2 * x) he
    constructor
    · intro h
      have h' := (mul_le_mul_iff_of_pos_right hR).2 h
      nlinarith only [h', he']
    · intro h
      apply (mul_le_mul_iff_of_pos_right hR).1
      nlinarith only [h, he']
  constructor
  · rintro ⟨m, v, hv, hz, hd, ht, hm, hp, hn⟩
    obtain ⟨hf, htd, hcap⟩ := region hv hz hm hp hn
    have htd' := (sq_le_sq₀ ht hd).mp htd
    refine ⟨hd, hf, ht, ?_⟩
    unfold axialLimit
    split_ifs with h₁ h₂
    · exact htd'
    · linarith
    · have hd0 : 0 < d := by
        by_contra! h
        have : d = 0 := le_antisymm h hd
        rw [this] at hf h₂
        norm_num at hf h₂
        nlinarith
      have hd1 : d < 1 := by
        by_contra! h
        have : d = 1 := by nlinarith
        rw [this] at hf h₂
        norm_num at hf h₂
        nlinarith
      exact (cut hd hf ht h₂).2
        ((low_tilt v hd0 hd1 ht (by linarith) hv hz hc).1 ⟨m, hm, hp, hn⟩)
  · rintro ⟨hd, hf, ht, hT⟩
    have htd := hT.trans (axialLimit_bounds hc hd hf).2
    have hrad : 0 ≤ d ^ 2 - t ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ ht hd).2 htd)
    let v : Vec := ![Real.sqrt (d ^ 2 - t ^ 2), 0, t]
    have hv : sq v = d ^ 2 := by simp [sq, v, Real.sq_sqrt hrad]
    have hz : v 2 = t := rfl
    have hd1 : d ≤ 1 := by nlinarith
    have hd2 : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
    suffices ∃ m : Vec, c ≤ m 2 ∧ sq (m + v) ≤ 1 ∧ sq (m - v) ≤ 1 by
      obtain ⟨m, hm, hp, hn⟩ := this
      exact ⟨m, v, hv, hz, hd, ht, hm, hp, hn⟩
    by_cases he0 : d = 0
    · have het : t = 0 := by linarith
      refine ⟨![0, 0, c], le_rfl, ?_, ?_⟩ <;>
        simpa [sq, v, he0, het] using (show c ^ 2 ≤ 1 by rw [he0] at hf; simpa using hf)
    by_cases he1 : d = 1
    · have hec : c = 0 := by rw [he1] at hf; nlinarith
      refine ⟨0, by simp [hec], ?_, ?_⟩
      · rw [zero_add, hv, he1]
        norm_num
      · rw [(lens_squares (0 : Vec) v).2, hv, he1]
        norm_num [sq, dot]
    have hcaph : t ≤ d ^ 2 → c ^ 2 * d ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
      intro htilt
      by_cases hc2 : c ≤ 1 - d ^ 2
      · have hR : 0 ≤ 1 - d ^ 2 := by linarith
        have h₁ := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hc hR).2 hc2) (sq_nonneg d)
        have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (sq_nonneg d)).2 htilt) hR
        nlinarith only [h₁, h₂]
      · exact (cut hd hf ht hc2).1 (by
          have hcfirst : ¬ c ≤ 1 - d := by linarith
          simpa [axialLimit, hcfirst, hc2] using hT)
    by_cases htilt : t ≤ d ^ 2
    · exact (low_tilt v (lt_of_le_of_ne hd (Ne.symm he0)) (lt_of_le_of_ne hd1 he1)
        ht htilt hv hz hc).2 (hcaph htilt)
    · have hcap : c ≤ 1 - t := by
        unfold axialLimit at hT
        split_ifs at hT with h₁ h₂
        · linarith
        · linarith
        · have h := (cut hd hf ht h₂).1 hT
          have hR : 0 < 1 - d ^ 2 := by
            nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hd1 he1))
              (show 0 < 1 + d by linarith)]
          have hcs := (sq_lt_sq₀ hR.le hc).2 (lt_of_not_ge h₂)
          have hts := (sq_lt_sq₀ (sq_nonneg d) ht).2 (lt_of_not_ge htilt)
          nlinarith only [h, mul_lt_mul_of_pos_right hcs (sq_pos_of_ne_zero he0),
            mul_lt_mul_of_pos_left hts hR]
      refine ⟨![0, 0, 1] - v, by simpa [hz] using hcap, ?_, ?_⟩
      · rw [sub_add_cancel]
        norm_num [sq]
      · simp [sq, v]
        nlinarith only [Real.sq_sqrt hrad, lt_of_not_ge htilt]

private abbrev Qubit := DensityState (Fin 2)
private abbrev coords (r : Qubit) : Vec :=
  WithLp.ofLp (bloch (CStarMatrix.ofMatrix.symm r.val))

private theorem norm_sq (v : Vec) : ‖WithLp.toLp 2 v‖ ^ 2 = sq v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq, Fin.sum_univ_three]

private theorem state_ball (r : Qubit) : sq (coords r) ≤ 1 := by
  have hpsd := Matrix.nonneg_iff_posSemidef.mp
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm r.2.1)
  have hn := norm_bloch_le_trace_of_posSemidef _ hpsd
  change ‖WithLp.toLp 2 (coords r)‖ ≤ ((Matrix.trace r.val).re) at hn
  have hb : ‖WithLp.toLp 2 (coords r)‖ ≤ (1 : ℝ) := by simpa [r.2.2] using hn
  rw [← norm_sq]
  nlinarith only [sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)) |>.2 hb]

private def toState (v : Vec) (hv : sq v ≤ 1) : Qubit := by
  let M := blochMatrix 1 (WithLp.toLp 2 v)
  have hH : M.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [M, blochMatrix]
  have htr : Matrix.trace M = 1 := by simp [M, blochMatrix_trace]
  have hs : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [htr, Fin.sum_univ_two] at h
    simpa using h.symm
  have hp : 0 ≤ hH.eigenvalues 0 * hH.eigenvalues 1 := by
    have h := congrArg Complex.re (hH.det_eq_prod_eigenvalues)
    rw [Fin.prod_univ_two] at h
    change (blochMatrix 1 (WithLp.toLp 2 v)).det.re = _ at h
    rw [det_bloch, norm_sq] at h
    simp [Complex.mul_re] at h
    linarith
  refine ⟨CStarMatrix.ofMatrix M, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    (hH.posSemidef_iff_eigenvalues_nonneg.mpr ?_).nonneg, htr⟩
  have nonneg_of_sum_prod (x y : ℝ) (hsum : x + y = 1) (hprod : 0 ≤ x * y) : 0 ≤ x := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hn (by linarith))
  intro i
  fin_cases i
  · exact nonneg_of_sum_prod _ _ hs hp
  · exact nonneg_of_sum_prod (hH.eigenvalues 1) (hH.eigenvalues 0)
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp)

private theorem coords_toState (v : Vec) (hv : sq v ≤ 1) : coords (toState v hv) = v := by
  change WithLp.ofLp (bloch (blochMatrix 1 (WithLp.toLp 2 v))) = v
  rw [bloch_blochMatrix]

private theorem state_eq (r : Qubit) :
    CStarMatrix.ofMatrix.symm r.val = blochMatrix 1 (WithLp.toLp 2 (coords r)) := by
  have hpsd := Matrix.nonneg_iff_posSemidef.mp
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm r.2.1)
  have h := (bloch_geometry_of_isHermitian _ hpsd.isHermitian).1
  change _ = blochMatrix (Matrix.trace r.val).re _ at h
  rw [r.2.2, Complex.one_re] at h
  exact h

/-- The book's north-pole affine amplitude-damping map on physical qubit states. -/
def dampedState (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (r : DensityState (Fin 2)) :
    DensityState (Fin 2) :=
  toState ![Real.sqrt a * coords r 0, Real.sqrt a * coords r 1, dampedAxis (1 - a) (coords r 2)]
    ((north_pole_ball_preserving_iff a (Real.sqrt a) ha0 ha1).2
      (Real.sq_sqrt ha0).le _ _ _ (state_ball r))

private theorem coords_dampedState (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (r : Qubit) :
    coords (dampedState a ha0 ha1 r) =
      ![Real.sqrt a * coords r 0, Real.sqrt a * coords r 1, dampedAxis (1 - a) (coords r 2)] := by
  unfold dampedState
  exact coords_toState _ _

/-- The arithmetic mean of the two excited-state populations in the standard basis. -/
def pairAverageExcitation (r s : DensityState (Fin 2)) : ℝ :=
  ((r.val 1 1).re + (s.val 1 1).re) / 2

/-- Absolute axial coordinate of the half-difference of the two Bloch vectors. -/
def axialHalfChord (r s : DensityState (Fin 2)) : ℝ :=
  |(coords r 2 - coords s 2) / 2|

private def midpoint (r s : Qubit) : Vec := fun i => (coords r i + coords s i) / 2
private def halfChord (r s : Qubit) : Vec := fun i => (coords r i - coords s i) / 2

private theorem excitation_iff (r s : Qubit) (c : ℝ) :
    pairAverageExcitation r s ≤ (1 - c) / 2 ↔ c ≤ midpoint r s 2 := by
  have diag (q : Qubit) : (q.val 1 1).re = (1 - coords q 2) / 2 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) (state_eq q)
    simpa [blochMatrix] using h
  simp only [pairAverageExcitation, diag, midpoint]
  constructor <;> intro h <;> linarith

private theorem traceDistance_halfChord (r s : Qubit) :
    traceDistance r s = Real.sqrt (sq (halfChord r s)) := by
  have hdiff : CStarMatrix.ofMatrix.symm r.val - CStarMatrix.ofMatrix.symm s.val =
      blochMatrix 0 (WithLp.toLp 2 (coords r - coords s)) := by
    rw [state_eq r, state_eq s]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [blochMatrix] <;> ring
  unfold traceDistance
  rw [hdiff, traceless_traceNorm]
  have hs := norm_sq (coords r - coords s)
  have hh : sq (coords r - coords s) = 4 * sq (halfChord r s) := by
    simp only [sq, halfChord, Pi.sub_apply]
    ring
  rw [hh] at hs
  have hn := Real.sqrt_nonneg (sq (halfChord r s))
  have hsq := Real.sq_sqrt (sq_nonneg' (halfChord r s))
  nlinarith [norm_nonneg (WithLp.toLp 2 (coords r - coords s)),
    mul_nonneg (norm_nonneg (WithLp.toLp 2 (coords r - coords s))) hn]

/-- For the physical affine map the translation cancels in the half-chord.
Trace distance is evaluated using the finite trace norm of the actual output states. -/
theorem traceDistance_dampedState (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (r s : DensityState (Fin 2)) :
    traceDistance (dampedState a ha0 ha1 r) (dampedState a ha0 ha1 s) =
      chordOutput a (traceDistance r s) (axialHalfChord r s) := by
  rw [traceDistance_halfChord, traceDistance_halfChord]
  unfold chordOutput
  congr 1
  rw [Real.sq_sqrt (sq_nonneg' _)]
  have axis (z w : ℝ) : (dampedAxis (1 - a) z - dampedAxis (1 - a) w) / 2 =
      a * ((z - w) / 2) := by simp [dampedAxis]; ring
  simp only [sq, halfChord, axialHalfChord, sq_abs, coords_dampedState]
  change ((Real.sqrt a * coords r 0 - Real.sqrt a * coords s 0) / 2) ^ 2 +
    ((Real.sqrt a * coords r 1 - Real.sqrt a * coords s 1) / 2) ^ 2 +
    ((dampedAxis (1 - a) (coords r 2) - dampedAxis (1 - a) (coords s 2)) / 2) ^ 2 = _
  rw [axis]
  have trans (z w : ℝ) : ((Real.sqrt a * z - Real.sqrt a * w) / 2) ^ 2 =
      a * ((z - w) / 2) ^ 2 := by
    rw [show (Real.sqrt a * z - Real.sqrt a * w) / 2 = Real.sqrt a * ((z - w) / 2) by ring,
      mul_pow, Real.sq_sqrt ha0]
  rw [trans, trans]
  ring

/-- Joint attainability of the axial magnitude and output distance at a fixed
input trace distance and pair-average excitation cap. -/
theorem amplitude_damping_chord_iff (a d c t D : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc : 0 ≤ c) :
    (∃ r s : DensityState (Fin 2), traceDistance r s = d ∧
      pairAverageExcitation r s ≤ (1 - c) / 2 ∧ axialHalfChord r s = t ∧
      traceDistance (dampedState a ha0 ha1 r) (dampedState a ha0 ha1 s) = D) ↔
    0 ≤ d ∧ d ^ 2 + c ^ 2 ≤ 1 ∧ 0 ≤ t ∧ t ≤ axialLimit d c ∧ D = chordOutput a d t := by
  constructor
  · rintro ⟨r, s, hd, he, ht, hD⟩
    have axial (r s : Qubit) (hd : traceDistance r s = d)
        (he : pairAverageExcitation r s ≤ (1 - c) / 2)
        (ht : axialHalfChord r s = t) (hsign : 0 ≤ halfChord r s 2) :
        0 ≤ d ∧ d ^ 2 + c ^ 2 ≤ 1 ∧ 0 ≤ t ∧ t ≤ axialLimit d c := by
      have hp : midpoint r s + halfChord r s = coords r := by
        funext i
        simp [midpoint, halfChord]
        ring
      have hn : midpoint r s - halfChord r s = coords s := by
        funext i
        simp [midpoint, halfChord]
        ring
      have hs := Real.sq_sqrt (sq_nonneg' (halfChord r s))
      rw [← traceDistance_halfChord, hd] at hs
      have hz : |halfChord r s 2| = t := ht
      rw [abs_of_nonneg hsign] at hz
      exact (axial_iff hc).1 ⟨midpoint r s, halfChord r s, hs.symm, hz,
        hd ▸ traceDistance_nonneg r s, ht ▸ abs_nonneg _, (excitation_iff r s c).1 he,
        hp ▸ state_ball r, hn ▸ state_ball s⟩
    have hgeom : 0 ≤ d ∧ d ^ 2 + c ^ 2 ≤ 1 ∧ 0 ≤ t ∧ t ≤ axialLimit d c := by
      by_cases hsign : 0 ≤ halfChord r s 2
      · exact axial r s hd he ht hsign
      · have hswap : halfChord s r 2 = -halfChord r s 2 := by unfold halfChord; ring
        apply axial s r ((traceDistance_symm s r).trans hd)
        · simpa [pairAverageExcitation, add_comm] using he
        · change |halfChord s r 2| = t
          change |halfChord r s 2| = t at ht
          simpa [hswap] using ht
        · linarith
    exact ⟨hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2,
      hD.symm.trans (by rw [traceDistance_dampedState, hd, ht])⟩
  · rintro ⟨hd, hf, ht, hT, hD⟩
    obtain ⟨m, v, hv, hz, -, -, hm, hp, hn⟩ := (axial_iff hc).2 ⟨hd, hf, ht, hT⟩
    let r := toState (m + v) hp
    let s := toState (m - v) hn
    have hv' : halfChord r s = v := by
      funext i
      simp [r, s, halfChord, coords_toState]
    have hm' : midpoint r s = m := by
      funext i
      simp [r, s, midpoint, coords_toState]
    have hd' : traceDistance r s = d := by
      rw [traceDistance_halfChord, hv', hv, Real.sqrt_sq hd]
    have ht' : axialHalfChord r s = t := by
      change |halfChord r s 2| = t
      rw [hv', hz, abs_of_nonneg ht]
    exact ⟨r, s, hd', (excitation_iff r s c).2 (hm' ▸ hm), ht',
      by rw [traceDistance_dampedState, hd', ht', hD]⟩

private theorem output_sq {a d t : ℝ} (ha0 : 0 ≤ a)
    (ht0 : 0 ≤ t) (htd : t ≤ d) :
    chordOutput a d t ^ 2 = a * d ^ 2 - a * (1 - a) * t ^ 2 := by
  have htd2 := (sq_le_sq₀ ht0 (ht0.trans htd)).2 htd
  unfold chordOutput
  apply Real.sq_sqrt
  nlinarith only [mul_nonneg ha0 (sub_nonneg.mpr htd2), mul_nonneg (sq_nonneg a) (sq_nonneg t)]

private theorem output_le_iff {a d x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hxd : x ≤ d) (hy : 0 ≤ y) (hyd : y ≤ d) :
    chordOutput a d x ≤ chordOutput a d y ↔ y ≤ x := by
  have hn (t : ℝ) : 0 ≤ chordOutput a d t := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (hn x) (hn y),
    output_sq ha0.le hx hxd, output_sq ha0.le hy hyd,
    sub_le_sub_iff_left, mul_le_mul_iff_of_pos_left (mul_pos ha0 (sub_pos.mpr ha1)),
    sq_le_sq₀ hy hx]

private theorem output_range {a d T D : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hT0 : 0 ≤ T) (hTd : T ≤ d) :
    (∃ t, 0 ≤ t ∧ t ≤ T ∧ D = chordOutput a d t) ↔
      chordOutput a d T ≤ D ∧ D ≤ Real.sqrt a * d := by
  have hd := hT0.trans hTd
  have upper : chordOutput a d 0 = Real.sqrt a * d := by
    unfold chordOutput
    rw [show a * d ^ 2 - a * (1 - a) * 0 ^ 2 = a * d ^ 2 by ring,
      Real.sqrt_mul ha0, Real.sqrt_sq hd]
  by_cases h0 : a = 0
  · subst a
    simp only [chordOutput, zero_mul, sub_zero, Real.sqrt_zero]
    exact ⟨fun ⟨_, _, _, h⟩ => ⟨h.ge, h.le⟩, fun ⟨h₁, h₂⟩ =>
      ⟨0, le_rfl, hT0, le_antisymm h₂ h₁⟩⟩
  by_cases h1 : a = 1
  · subst a
    simp only [chordOutput, one_mul, sub_self, zero_mul, sub_zero, Real.sqrt_one, Real.sqrt_sq hd]
    exact ⟨fun ⟨_, _, _, h⟩ => ⟨h.ge, h.le⟩, fun ⟨h₁, h₂⟩ =>
      ⟨0, le_rfl, hT0, le_antisymm h₂ h₁⟩⟩
  have ha := lt_of_le_of_ne ha0 (Ne.symm h0)
  have hb := lt_of_le_of_ne ha1 h1
  rw [← upper]
  constructor
  · rintro ⟨t, ht, htT, rfl⟩
    exact ⟨(output_le_iff ha hb hT0 hTd ht (htT.trans hTd)).2 htT,
      (output_le_iff ha hb ht (htT.trans hTd) le_rfl hd).2 ht⟩
  · rintro ⟨hl, hu⟩
    have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans hl
    have hk : 0 < a * (1 - a) := mul_pos ha (sub_pos.mpr hb)
    have hu' : D ^ 2 ≤ chordOutput a d 0 ^ 2 := (sq_le_sq₀ hD (Real.sqrt_nonneg _)).2 hu
    rw [output_sq ha0 le_rfl hd] at hu'
    have hrad : 0 ≤ (a * d ^ 2 - D ^ 2) / (a * (1 - a)) := by
      apply div_nonneg _ hk.le
      norm_num at hu'
      linarith
    let t := Real.sqrt ((a * d ^ 2 - D ^ 2) / (a * (1 - a)))
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have he : t ^ 2 * (a * (1 - a)) = a * d ^ 2 - D ^ 2 := by
      dsimp [t]
      rw [Real.sq_sqrt hrad, div_mul_cancel₀ _ hk.ne']
    have hl' : chordOutput a d T ^ 2 ≤ D ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hD).2 hl
    rw [output_sq ha0 hT0 hTd] at hl'
    have htT : t ≤ T := by
      apply (sq_le_sq₀ ht hT0).1
      apply (mul_le_mul_iff_of_pos_right hk).1
      rw [he]
      linarith
    refine ⟨t, ht, htT, ?_⟩
    have hn : 0 ≤ chordOutput a d t := Real.sqrt_nonneg _
    have hs : D ^ 2 = chordOutput a d t ^ 2 := by
      rw [output_sq ha0 ht (htT.trans hTd)]
      linarith
    exact le_antisymm ((sq_le_sq₀ hD hn).1 hs.le) ((sq_le_sq₀ hn hD).1 hs.ge)

/-- The attainable output distances fill the sharp interval on the feasible preparation
region and are empty outside it. For partial damping the two boundary distances select
exactly the maximal axial tilt and the horizontal chord, respectively. -/
theorem amplitude_damping_distance_interval (a d c D : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc : 0 ≤ c) :
    ((∃ r s : DensityState (Fin 2), traceDistance r s = d ∧
      pairAverageExcitation r s ≤ (1 - c) / 2 ∧
      traceDistance (dampedState a ha0 ha1 r) (dampedState a ha0 ha1 s) = D) ↔
    0 ≤ d ∧ d ^ 2 + c ^ 2 ≤ 1 ∧ chordOutput a d (axialLimit d c) ≤ D ∧
      D ≤ Real.sqrt a * d) ∧
    (0 < a → a < 1 → ∀ r s : DensityState (Fin 2), traceDistance r s = d →
      pairAverageExcitation r s ≤ (1 - c) / 2 →
      let out := traceDistance (dampedState a ha0 ha1 r) (dampedState a ha0 ha1 s)
      (out = chordOutput a d (axialLimit d c) ↔ axialHalfChord r s = axialLimit d c) ∧
      (out = Real.sqrt a * d ↔ axialHalfChord r s = 0)) := by
  constructor
  · constructor
    · rintro ⟨r, s, hd, he, hD⟩
      obtain ⟨hd0, hf, ht, hT, hval⟩ :=
        (amplitude_damping_chord_iff a d c _ D ha0 ha1 hc).1 ⟨r, s, hd, he, rfl, hD⟩
      obtain ⟨hT0, hTd⟩ := axialLimit_bounds hc hd0 hf
      exact ⟨hd0, hf, (output_range ha0 ha1 hT0 hTd).1 ⟨_, ht, hT, hval⟩⟩
    · rintro ⟨hd, hf, hlo, hhi⟩
      obtain ⟨hT0, hTd⟩ := axialLimit_bounds hc hd hf
      obtain ⟨t, ht, hT, hval⟩ := (output_range ha0 ha1 hT0 hTd).2 ⟨hlo, hhi⟩
      obtain ⟨r, s, hr, he, -, hD⟩ :=
        (amplitude_damping_chord_iff a d c t D ha0 ha1 hc).2 ⟨hd, hf, ht, hT, hval⟩
      exact ⟨r, s, hr, he, hD⟩
  · intro ha hb r s hr he
    dsimp only
    obtain ⟨hd, hf, ht, htT, hout⟩ :=
      (amplitude_damping_chord_iff a d c _ _ ha0 ha1 hc).1 ⟨r, s, hr, he, rfl, rfl⟩
    obtain ⟨hT, hTd⟩ := axialLimit_bounds hc hd hf
    have hupper : chordOutput a d 0 = Real.sqrt a * d := by
      unfold chordOutput
      rw [show a * d ^ 2 - a * (1 - a) * 0 ^ 2 = a * d ^ 2 by ring,
        Real.sqrt_mul ha0, Real.sqrt_sq hd]
    rw [hout, ← hupper]
    have inject {x y : ℝ} (hx : 0 ≤ x) (hxd : x ≤ d) (hy : 0 ≤ y) (hyd : y ≤ d) :
        chordOutput a d x = chordOutput a d y ↔ x = y := by
      rw [le_antisymm_iff, output_le_iff ha hb hx hxd hy hyd,
        output_le_iff ha hb hy hyd hx hxd, and_comm, ← le_antisymm_iff]
    exact ⟨inject ht (htT.trans hTd) hT hTd, inject ht (htT.trans hTd) le_rfl hd⟩

end

end D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
