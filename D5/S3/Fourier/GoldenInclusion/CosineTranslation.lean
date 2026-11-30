/- GID: D5/S3/Fourier/GoldenInclusion/CosineTranslation
   generality: I
   mirror-B: D5/B/S3/Fourier/GoldenInclusion/CosineTranslation
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: none
   digest: The real translation error equals a torus supremum with a unique zero. -/

import D5.S1.Phase.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The golden cosine sum and its real almost periods

For the scale `u = 1` in Przybylski, arXiv:2611.00973v3, the translation
supremum over real time can be read on the two-dimensional unit torus.
-/

namespace D5.S3.Fourier.GoldenInclusion

noncomputable section

open Set
open scoped Topology

local notation "φ" => Real.goldenRatio

/-- The phase torus with both coordinates measured in turns. -/
abbrev Torus := UnitAddCircle × UnitAddCircle

/-- The phase of real time for the golden cosine sum. -/
def timePhase (t : ℝ) : Torus := (↑t, ↑(φ * t))

@[simp] theorem timePhase_zero : timePhase 0 = 0 := by
  simp [timePhase]

theorem timePhase_add (t s : ℝ) : timePhase (t + s) = timePhase t + timePhase s := by
  simp [timePhase, mul_add]

theorem continuous_timePhase : Continuous timePhase :=
  (AddCircle.continuous_mk' 1).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))

private theorem denseRange_timePhase : DenseRange timePhase := by
  have hd := (AddCircle.denseRange_zsmul_coe_iff (a := φ) (p := 1)).2
    (by simpa using Real.goldenRatio_irrational)
  rintro ⟨x, y⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  let fiber (q : UnitAddCircle) : Torus := (↑u, ↑(φ * u) + q)
  have hcont : Continuous fiber :=
    (continuous_const : Continuous (fun _ : UnitAddCircle => (↑u : UnitAddCircle))).prodMk
      ((continuous_const : Continuous (fun _ : UnitAddCircle => (↑(φ * u) : UnitAddCircle))).add
        continuous_id)
  have hclosed : IsClosed {q | fiber q ∈ closure (range timePhase)} :=
    isClosed_closure.preimage hcont
  have hf (q : UnitAddCircle) : fiber q ∈ closure (range timePhase) := by
    refine hd.induction_on q hclosed fun n => subset_closure ?_
    refine ⟨u + (n : ℝ), ?_⟩
    have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp [zsmul_eq_mul]⟩
    have hφn : (↑(φ * (n : ℝ)) : UnitAddCircle) = n • (↑φ : UnitAddCircle) := by
      rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    simp only [timePhase, fiber, mul_add, AddCircle.coe_add, hn, add_zero, hφn]
  simpa [fiber] using hf (y - (↑(φ * u) : UnitAddCircle))

private def circleCos (x : UnitAddCircle) : ℝ :=
  (AddCircle.toCircle x : ℂ).re

@[simp] private theorem circleCos_coe (x : ℝ) :
    circleCos (↑x : UnitAddCircle) = Real.cos (2 * Real.pi * x) := by
  simpa [circleCos, AddCircle.toCircle_apply_mk, Circle.coe_exp] using
    Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)

private theorem continuous_circleCos : Continuous circleCos :=
  Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private theorem circleCos_bounds (x : UnitAddCircle) :
    -1 ≤ circleCos x ∧ circleCos x ≤ 1 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleCos_coe]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private theorem circleCos_eq_one_iff (x : UnitAddCircle) : circleCos x = 1 ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  change circleCos (↑r) = 1 ↔ (↑r : UnitAddCircle) = 0
  rw [circleCos_coe, Real.cos_eq_one_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
    simpa [mul_comm] using hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩

/-- The golden cosine observable in the phases `(x,y)` of `(t,φt)`. -/
def torusCosine (z : Torus) : ℝ :=
  2 * (1 + circleCos z.2) * (1 + circleCos (z.1 + z.2)) - 2

theorem continuous_torusCosine : Continuous torusCosine := by
  have hy := continuous_circleCos.comp (continuous_snd : Continuous (Prod.snd : Torus → _))
  have hxy := continuous_circleCos.comp
    (continuous_fst.add continuous_snd : Continuous (fun z : Torus => z.1 + z.2))
  unfold torusCosine
  exact ((continuous_const.mul (continuous_const.add hy)).mul
    (continuous_const.add hxy)).sub continuous_const

/-- The product of cosine squares on representatives of the two circle phases. -/
theorem torusCosine_coe_eq_product (x y : ℝ) :
    torusCosine (↑x, ↑y) =
      8 * Real.cos (Real.pi * y) ^ 2 * Real.cos (Real.pi * (x + y)) ^ 2 - 2 := by
  simp only [torusCosine, ← AddCircle.coe_add, circleCos_coe, mul_assoc, Real.cos_two_mul]
  ring

/-- Przybylski's cosine sum at scale `u = 1`. -/
def cosineSum (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t) + 2 * Real.cos (2 * Real.pi * φ * t) +
    2 * Real.cos (2 * Real.pi * φ ^ 2 * t) + Real.cos (2 * Real.pi * φ ^ 3 * t)

/-- The four frequencies of the source become the characters of `(x,y)` on the torus. -/
theorem torusCosine_coe_eq_sum (x y : ℝ) :
    torusCosine (↑x, ↑y) =
      Real.cos (2 * Real.pi * x) + 2 * Real.cos (2 * Real.pi * y) +
        2 * Real.cos (2 * Real.pi * (x + y)) + Real.cos (2 * Real.pi * (x + 2 * y)) := by
  simp only [torusCosine, ← AddCircle.coe_add, circleCos_coe]
  rw [show 2 * Real.pi * x = 2 * Real.pi * (x + y) - 2 * Real.pi * y by ring,
    show 2 * Real.pi * (x + 2 * y) = 2 * Real.pi * (x + y) + 2 * Real.pi * y by ring,
    Real.cos_sub, Real.cos_add]
  ring

theorem cosineSum_eq_torusCosine (t : ℝ) : cosineSum t = torusCosine (timePhase t) := by
  have hcube : φ ^ 3 = 1 + 2 * φ := by
    nlinarith [Real.goldenRatio_sq, congrArg (φ * ·) Real.goldenRatio_sq]
  rw [timePhase, torusCosine_coe_eq_sum, cosineSum, Real.goldenRatio_sq, hcube]
  ring_nf

theorem cosineSum_eq_product (t : ℝ) :
    cosineSum t = 8 * Real.cos (Real.pi * φ * t) ^ 2 *
      Real.cos (Real.pi * φ ^ 2 * t) ^ 2 - 2 := by
  rw [cosineSum_eq_torusCosine, timePhase, torusCosine_coe_eq_product, Real.goldenRatio_sq]
  ring_nf

private theorem torusCosine_bounds (z : Torus) :
    -2 ≤ torusCosine z ∧ torusCosine z ≤ 6 := by
  obtain ⟨ha, ha'⟩ := circleCos_bounds z.2
  obtain ⟨hb, hb'⟩ := circleCos_bounds (z.1 + z.2)
  unfold torusCosine
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1 + circleCos z.2 by linarith)
      (show 0 ≤ 1 + circleCos (z.1 + z.2) by linarith)]
  · nlinarith [mul_le_mul (show 1 + circleCos z.2 ≤ 2 by linarith)
      (show 1 + circleCos (z.1 + z.2) ≤ 2 by linarith) (by linarith) (by norm_num)]

/-- The phases of the unique maximum of the torus observable. -/
theorem torusCosine_eq_six_iff (z : Torus) : torusCosine z = 6 ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨ha, ha'⟩ := circleCos_bounds z.2
    obtain ⟨hb, hb'⟩ := circleCos_bounds (z.1 + z.2)
    have hprod : (1 + circleCos z.2) * (1 + circleCos (z.1 + z.2)) = 4 := by
      unfold torusCosine at h
      nlinarith
    have hleft : circleCos z.2 = 1 := by
      have := mul_le_mul_of_nonneg_left (show 1 + circleCos (z.1 + z.2) ≤ 2 by linarith)
        (show 0 ≤ 1 + circleCos z.2 by linarith)
      nlinarith
    have hright : circleCos (z.1 + z.2) = 1 := by rw [hleft] at hprod; linarith
    have hy := (circleCos_eq_one_iff _).1 hleft
    have hx := (circleCos_eq_one_iff _).1 hright
    rw [hy, add_zero] at hx
    exact Prod.ext hx hy
  · rintro rfl
    norm_num [torusCosine, (circleCos_eq_one_iff (0 : UnitAddCircle)).2 rfl]

/-- The true supremum over all real evaluation times. -/
def translationError (τ : ℝ) : ℝ :=
  ⨆ t : ℝ, |cosineSum (t + τ) - cosineSum t|

/-- The supremum of the displacement over the whole phase torus. -/
def torusDisplacement (h : Torus) : ℝ :=
  ⨆ z : Torus, |torusCosine (z + h) - torusCosine z|

private theorem pointDisplacement_le_eight (h z : Torus) :
    |torusCosine (z + h) - torusCosine z| ≤ 8 := by
  obtain ⟨ha, hb⟩ := torusCosine_bounds (z + h)
  obtain ⟨hc, hd⟩ := torusCosine_bounds z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem le_torusDisplacement (h z : Torus) :
    |torusCosine (z + h) - torusCosine z| ≤ torusDisplacement h :=
  le_ciSup (f := fun w => |torusCosine (w + h) - torusCosine w|)
    ⟨8, fun _ ⟨w, hw⟩ => hw ▸ pointDisplacement_le_eight h w⟩ z

theorem torusDisplacement_nonneg (h : Torus) : 0 ≤ torusDisplacement h :=
  (abs_nonneg _).trans (le_torusDisplacement h 0)

/-- The real supremum equals the torus supremum for every real shift. -/
theorem translationError_eq_torusDisplacement (τ : ℝ) :
    translationError τ = torusDisplacement (timePhase τ) := by
  have heval (t : ℝ) : |cosineSum (t + τ) - cosineSum t| =
      |torusCosine (timePhase t + timePhase τ) - torusCosine (timePhase t)| := by
    rw [cosineSum_eq_torusCosine, cosineSum_eq_torusCosine, timePhase_add]
  have hbound : BddAbove (range (fun t : ℝ => |cosineSum (t + τ) - cosineSum t|)) :=
    ⟨8, fun _ ⟨t, ht⟩ => ht ▸ (heval t).le.trans (pointDisplacement_le_eight _ _)⟩
  apply le_antisymm
  · exact ciSup_le fun t => (heval t).le.trans (le_torusDisplacement _ _)
  · apply ciSup_le
    intro z
    refine denseRange_timePhase.induction_on z (isClosed_le ?_ continuous_const) ?_
    · exact ((continuous_torusCosine.comp (continuous_id.add continuous_const)).sub
        continuous_torusCosine).abs
    · intro t
      exact (heval t).ge.trans (le_ciSup hbound t)

theorem continuous_torusDisplacement : Continuous torusDisplacement := by
  have hc : Continuous (fun p : Torus × Torus =>
      |torusCosine (p.2 + p.1) - torusCosine p.2|) :=
    ((continuous_torusCosine.comp (continuous_snd.add continuous_fst)).sub
      (continuous_torusCosine.comp continuous_snd)).abs
  change Continuous (fun h : Torus => sSup (range fun z : Torus =>
    |torusCosine (z + h) - torusCosine z|))
  simpa only [image_univ] using
    (isCompact_univ : IsCompact (univ : Set Torus)).continuous_sSup
      (f := fun h z => |torusCosine (z + h) - torusCosine z|) hc

/-- The torus has no nonzero translation preserving the observable. -/
theorem torusDisplacement_eq_zero_iff (h : Torus) :
    torusDisplacement h = 0 ↔ h = 0 := by
  constructor
  · intro hh
    have h0 := (torusCosine_eq_six_iff (0 : Torus)).2 rfl
    have hz := le_torusDisplacement h 0
    rw [hh, zero_add, abs_nonpos_iff, sub_eq_zero, h0] at hz
    exact (torusCosine_eq_six_iff h).1 hz
  · rintro rfl
    simp [torusDisplacement]

/-- For real phase representatives the zero displacements are exactly the integer lattice. -/
theorem torusDisplacement_coe_eq_zero_iff (x y : ℝ) :
    torusDisplacement (↑x, ↑y) = 0 ↔ ∃ n m : ℤ, (n : ℝ) = x ∧ (m : ℝ) = y := by
  rw [torusDisplacement_eq_zero_iff]
  change ((↑x : UnitAddCircle), (↑y : UnitAddCircle)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ => ⟨n, m, hn, hm⟩,
    fun ⟨n, m, hn, hm⟩ => ⟨⟨n, hn⟩, ⟨m, hm⟩⟩⟩

theorem translationError_eq_zero_iff (τ : ℝ) : translationError τ = 0 ↔ τ = 0 := by
  rw [translationError_eq_torusDisplacement]
  constructor
  · intro h
    obtain ⟨n, m, hn, hm⟩ := (torusDisplacement_coe_eq_zero_iff τ (φ * τ)).1 h
    subst τ
    have hn0 : D5.S1.Phase.goldenPhase n = D5.S1.Phase.goldenPhase 0 := by
      rw [D5.S1.Phase.goldenPhase_zero, D5.S1.Phase.goldenPhase, mul_comm (n : ℝ) φ]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simpa [zsmul_eq_mul] using hm⟩
    simp [D5.S1.Phase.goldenPhase_injective hn0]
  · rintro rfl
    rw [timePhase_zero, torusDisplacement_eq_zero_iff]

/-- Every sufficiently small displacement lies in a prescribed neighborhood of zero. -/
theorem torusDisplacement_localizes {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ h : Torus, torusDisplacement h ≤ η → dist h 0 < δ := by
  let K : Set Torus := {h | δ ≤ dist h 0}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  by_cases hne : K.Nonempty
  · obtain ⟨hmin, hmem, hminle⟩ :=
      hK.exists_isMinOn hne continuous_torusDisplacement.continuousOn
    have hpos : 0 < torusDisplacement hmin := by
      refine lt_of_le_of_ne (torusDisplacement_nonneg hmin) (Ne.symm ?_)
      intro hz
      have e := (torusDisplacement_eq_zero_iff hmin).1 hz
      have hm : δ ≤ dist hmin 0 := hmem
      rw [e, dist_self] at hm
      exact hδ.not_ge hm
    refine ⟨torusDisplacement hmin / 2, by positivity, fun h hh => ?_⟩
    by_contra! hbad
    have hle : torusDisplacement hmin ≤ torusDisplacement h :=
      hminle (show h ∈ K from hbad)
    linarith
  · refine ⟨1, zero_lt_one, fun h _ => ?_⟩
    exact lt_of_not_ge fun hh => hne ⟨h, hh⟩

/-- Definition 2.9 uses every real shift and allows equality at the tolerance. -/
def almostPeriods (ε : ℝ) : Set ℝ := {τ | translationError τ ≤ ε}

theorem mem_almostPeriods_iff (ε τ : ℝ) :
    τ ∈ almostPeriods ε ↔ torusDisplacement (timePhase τ) ≤ ε := by
  change translationError τ ≤ ε ↔ _
  rw [translationError_eq_torusDisplacement]

theorem isClosed_almostPeriods (ε : ℝ) : IsClosed (almostPeriods ε) := by
  have h : almostPeriods ε = {τ | torusDisplacement (timePhase τ) ≤ ε} :=
    Set.ext fun τ => mem_almostPeriods_iff ε τ
  rw [h]
  exact isClosed_le (continuous_torusDisplacement.comp continuous_timePhase) continuous_const

/-- Small almost periods in phase space are close to integer representatives in both coordinates. -/
theorem almostPeriods_localize {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ τ ∈ almostPeriods η,
      |τ - round τ| < δ ∧ |φ * τ - round (φ * τ)| < δ := by
  obtain ⟨η, hη, hlocal⟩ := torusDisplacement_localizes hδ
  refine ⟨η, hη, fun τ hτ => ?_⟩
  have h := hlocal (timePhase τ) ((mem_almostPeriods_iff η τ).1 hτ)
  simpa [Prod.dist_eq, dist_zero_right, timePhase, UnitAddCircle.norm_eq, max_lt_iff] using h

/-- The positive lengths for which every closed interval meets the actual almost periods. -/
def inclusionLengths (ε : ℝ) : Set ℝ :=
  {L | 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ almostPeriods ε, τ ∈ Icc a (a + L)}

/-- The real almost periods are relatively dense at every positive tolerance. -/
theorem inclusionLengths_nonempty {ε : ℝ} (hε : 0 < ε) : (inclusionLengths ε).Nonempty := by
  let U (t : ℝ) : Set Torus := {z | torusDisplacement (z + timePhase t) < ε}
  have hopen (t : ℝ) : IsOpen (U t) :=
    isOpen_lt (continuous_torusDisplacement.comp (continuous_id.add continuous_const))
      continuous_const
  have hcover : (univ : Set Torus) ⊆ ⋃ t : ℝ, U t := by
    intro z _
    let V : Set Torus := {w | torusDisplacement (z + w) < ε}
    have ho : IsOpen V :=
      isOpen_lt (continuous_torusDisplacement.comp (continuous_const.add continuous_id))
        continuous_const
    have hv : -z ∈ V := by
      change torusDisplacement (z + -z) < ε
      rwa [add_neg_cancel, (torusDisplacement_eq_zero_iff 0).2 rfl]
    obtain ⟨t, ht⟩ := denseRange_timePhase.exists_mem_open ho ⟨-z, hv⟩
    exact mem_iUnion.2 ⟨t, ht⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  obtain ⟨B, hB⟩ := (T.finite_toSet.image (fun t : ℝ => |t|)).bddAbove
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * R, by positivity, fun a => ?_⟩
  obtain ⟨t, ht⟩ := mem_iUnion.1 (hT (mem_univ (timePhase (a + R))))
  obtain ⟨htT, hret⟩ := mem_iUnion.1 ht
  have htB : |t| ≤ R := (hB (mem_image_of_mem _ htT)).trans (le_max_right _ _)
  have hinterval := abs_le.1 htB
  refine ⟨a + R + t, (mem_almostPeriods_iff _ _).2 ?_, ⟨by linarith, by linarith⟩⟩
  rw [timePhase_add]
  exact hret.le

/-- The inclusion length asked about in §8.8, for positive tolerances. -/
def inclusionLength (ε : ℝ) : ℝ := sInf (inclusionLengths ε)

end

end D5.S3.Fourier.GoldenInclusion
