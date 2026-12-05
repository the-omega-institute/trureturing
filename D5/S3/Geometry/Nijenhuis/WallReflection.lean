/- GID: D5/S3/Geometry/Nijenhuis/WallReflection
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/WallReflection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original-time wall reflection and its projected velocity and momentum limits. -/

import D5.S3.Geometry.Nijenhuis.OrderedEndpoint
import Mathlib.Analysis.Calculus.LHopital

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Function Polynomial
open scoped Topology
open D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open D5.S3.Geometry.Nijenhuis.ReverseAttachment
open D5.S3.Geometry.Nijenhuis.OrderedEndpoint

namespace D5.S3.Geometry.Nijenhuis.WallReflection

noncomputable section

/-- Normalize a configuration velocity by the speed function of an auxiliary metric. -/
def unitVelocity (N : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (x v : ℝ × ℝ) : ℝ × ℝ :=
  (N (x,v))⁻¹ • v

/-- Physical velocity uses the original Hamiltonian time even on the incoming
germ parametrized by the positive distance from the endpoint. The cusp is
expressed by cubing the transverse displacement and squaring the time. -/
structure WallProfile (c : ℝ[X]) (a σ : ℝ) (η : ℝ → Phase) : Prop where
  momentum : Tendsto (fun q => |(η q).2.2|) (𝓝[>] (0 : ℝ)) atTop
  cusp : Tendsto (fun q => (-(orderedRoots (η q)).1.2)^3 / q^2) (𝓝[>] (0 : ℝ))
    (𝓝 (9*c.eval 0/(2*a^2)))
  ray : ∀ N : (ℝ × ℝ) × (ℝ × ℝ) → ℝ,
    (∀ x v (r : ℝ), N (x,r • v) = |r| * N (x,v)) →
    0 < N ((-a,0),(1,-a)) →
    ContinuousAt N ((-a,0), σ • (1,-a)) →
    Tendsto (fun q => unitVelocity N (η q).1 (hamiltonianField (originalHamiltonian c) (η q)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (σ • unitVelocity N (-a,0) (1,-a)))

variable {c : ℝ[X]} {E J a p P b : ℝ} {γ : ℝ → Phase} {S : ℝ → ℝ}

private theorem liftedLimits (h : PhysicalLift c E J a p P γ b S) (ha : 0 < a) :
    let u := fun τ => (γ τ).1.2
    Tendsto (fun τ => u τ / τ) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(4*a))) ∧
    Tendsto (fun τ => physicalClock u τ / τ^3) (𝓝[≠] (0 : ℝ)) (𝓝 ((-P/(4*a))^2/3)) ∧
    Tendsto (fun τ => u τ * (Φ (γ τ)).2.2) (𝓝[≠] (0 : ℝ)) (𝓝 (-P/(2*a))) := by
  dsimp only
  let u : ℝ → ℝ := fun τ => (γ τ).1.2
  let k := -P/(4*a)
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ Ioo (-b) b :=
    Ioo_mem_nhds (neg_lt_zero.mpr h.radius) h.radius
  have hg := (h.lifted 0 ⟨neg_lt_zero.mpr h.radius, h.radius⟩).2.1.continuousAt.tendsto
  rw [h.wall] at hg
  have hu0 : (γ 0).1.2 = 0 := congrArg (fun s : Phase => s.1.2) h.wall
  have hsl : Tendsto (fun τ => u τ / τ) (𝓝[≠] (0 : ℝ)) (𝓝 k) := by
    simpa only [u, k, hu0, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul]
      using h.normal.tendsto_slope_zero
  refine ⟨hsl, ?_, ?_⟩
  · apply HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun τ => u τ ^ 2) (g' := fun τ : ℝ => 3*τ^2)
    · have hpunct : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), τ ∈ Ioo (-b) b :=
        mem_nhdsWithin_of_mem_nhds hnear
      exact hpunct.mono fun τ ht => (h.lifted τ ht).1
    · exact Eventually.of_forall fun τ => by simpa using hasDerivAt_pow 3 τ
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with τ hτ
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hτ)
    · have ht := (h.lifted 0 ⟨neg_lt_zero.mpr h.radius,h.radius⟩).1.continuousAt.tendsto
      have hzero : physicalClock u 0 = 0 := intervalIntegral.integral_same
      rw [hzero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).pow 3
    · apply ((hsl.pow 2).div_const 3).congr'
      exact Eventually.of_forall fun τ => by
        change (u τ / τ)^2 / 3 = u τ^2 / (3*τ^2)
        rw [div_pow, div_div, mul_comm (τ^2)]
  · have hΓ := hg.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    have hx := hΓ.fst_nhds.fst_nhds
    have hu := hΓ.fst_nhds.snd_nhds
    have hp := hΓ.snd_nhds.fst_nhds
    have hP := hΓ.snd_nhds.snd_nhds
    have hform := ((hP.neg.div_const 2).sub (hu.mul hp)).div
      (hx.add (hu.pow 2)) (by simpa using ha.ne')
    simp only [zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hform
    have hlim : -P / 2 / a = -P / (2*a) := by ring
    rw [hlim] at hform
    apply hform.congr'
    filter_upwards [hsl.eventually (isOpen_ne.mem_nhds h.transverse),
      mem_nhdsWithin_of_mem_nhds hnear] with τ hτ ht
    have hun : u τ ≠ 0 := fun hz => hτ (by simp [hz])
    have hxpos := (h.lifted τ ht).2.2.1
    have hd : (γ τ).1.1 + u τ^2 ≠ 0 := (add_pos_of_pos_of_nonneg hxpos (sq_nonneg _)).ne'
    dsimp [u] at hun hd ⊢
    simp only [Φ, Function.comp_apply, foldPhase, companionPhase, sub_neg_eq_add]
    field_simp

private theorem profile (h : PhysicalLift c E J a p P γ b S) (ha : 0 < a)
    (hP : P^2 = 8*c.eval 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hη : OriginalSide c E J a p σ (fun q => Φ (γ (S (σ*q)))))
    (hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let u := fun τ => (γ τ).1.2
      t ∈ Ioo (physicalClock u (-b)) (physicalClock u b) ∧ S t ∈ Ioo (-b) b ∧
        (0 < S t ↔ 0 < t) ∧ (S t < 0 ↔ t < 0) ∧
        u (S t) ≠ 0 ∧ HasDerivAt S ((u (S t))^2)⁻¹ t) :
    WallProfile c a σ (fun q => Φ (γ (S (σ*q)))) := by
  let η := fun q => Φ (γ (S (σ*q)))
  let τ := fun q => S (σ*q)
  let u := fun t => (γ t).1.2
  let k := -P/(4*a)
  have hkn : k ≠ 0 := h.transverse
  have hσn : σ ≠ 0 := by rcases hσ with he | he <;> simp [he]
  have hs2 : σ^2 = 1 := by rcases hσ with he | he <;> simp [he]
  have hsabs : |σ| = 1 := by rcases hσ with he | he <;> simp [he]
  have htime := outward_tendsto hσn
  have hdom := htime.eventually hnear
  have hτ0 : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := h.inverse_continuous.continuousAt (Ioo_mem_nhds h.lower h.upper)
    exact (h.inverse_zero ▸ hc.tendsto).comp (htime.mono_right nhdsWithin_le_nhds)
  have hpos : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < σ*τ q := by
    filter_upwards [hdom, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hd hq
    have hq' := mem_Ioi.mp hq
    rcases hσ with he | he
    · have ht0 : 0 < σ*q := by simpa [he] using hq'
      simpa [he, τ] using hd.2.2.1.mpr ht0
    · have ht0 : σ*q < 0 := by simpa [he] using hq'
      simpa [he, τ] using hd.2.2.2.1.mpr ht0
  have hτ : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ0, hpos.mono fun q hq hzero =>
      hq.ne' (by change τ q = 0 at hzero; simp [hzero])⟩
  obtain ⟨hsl,hclock,hmom⟩ := liftedLimits h ha
  have hz : Tendsto (fun q => τ q * (η q).2.2) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hl := (hmom.comp hτ).div (hsl.comp hτ) hkn
    have hK : -P/(2*a) / k = 2 := by
      have hnP : P ≠ 0 := fun he => hkn (by simp [k, he])
      dsimp [k]
      field_simp
      ring
    rw [hK] at hl
    apply hl.congr'
    filter_upwards [hdom,hpos] with q hd hq
    have hu : u (τ q) ≠ 0 := hd.2.2.2.2.1
    have ht : τ q ≠ 0 := fun he => hq.ne' (by simp [he])
    change (u (τ q)*(η q).2.2) / (u (τ q)/τ q) = τ q * (η q).2.2
    field_simp
  have hbase := hη.2.fst_nhds
  have hcov := hη.2.snd_nhds
  have hscale : Tendsto (fun q => σ*τ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hτ0.const_mul σ
  have hvel : Tendsto
      (fun q => (σ*τ q) • (hamiltonianField (originalHamiltonian c) (η q)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (σ • ((2 : ℝ) • ((1,-a) : ℝ × ℝ)))) := by
    have h2 := (hscale.mul hcov).add ((hz.const_mul σ).mul hbase.fst_nhds)
    have hv := (hz.const_mul σ).prodMk_nhds h2
    have hlim : ((σ*2 : ℝ), 0 * -p + σ*2 * -a) =
        σ • ((2 : ℝ) • ((1,-a) : ℝ × ℝ)) := by simp [Prod.smul_mk, smul_eq_mul, mul_assoc]
    rw [hlim] at hv
    apply hv.congr'
    filter_upwards [hη.1] with q hq
    rw [configurationField c (η q) hq.1]
    simp only [Prod.smul_mk, smul_eq_mul]
    congr 1 <;> ring
  constructor
  · have hinv : Tendsto (fun q => (σ*τ q)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hscale, hpos⟩)
    apply (hinv.atTop_mul_pos (show (0 : ℝ) < |(2 : ℝ)| by norm_num) hz.abs).congr'
    filter_upwards [hpos] with q hq
    have hτabs : |τ q| = σ*τ q := by rw [← abs_of_pos hq, abs_mul, hsabs, one_mul]
    change (σ*τ q)⁻¹ * |τ q * (η q).2.2| = |(η q).2.2|
    rw [abs_mul, hτabs, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  · have hclock' := hclock.comp hτ
    have hratio := ((hsl.comp hτ).pow 6).div (hclock'.pow 2)
      (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hkn) (by norm_num)))
    have hconst : k^6 / (k^2/3)^2 = 9*c.eval 0/(2*a^2) := by
      calc
        k^6 / (k^2/3)^2 = 9*k^2 := by field_simp; ring
        _ = 9*c.eval 0/(2*a^2) := by
          dsimp [k]
          rw [div_pow, neg_sq, hP]
          field_simp
          ring
    rw [hconst] at hratio
    apply hratio.congr'
    filter_upwards [hdom,hpos,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hd hq hq0
    have ht : τ q ≠ 0 := fun he => hq.ne' (by simp [he])
    have hqn := (mem_Ioi.mp hq0).ne'
    have hT : physicalClock u (τ q) = σ*q := h.clock_inverse _ hd.1
    have hx := (h.lifted _ hd.2.1).2.2.1
    have hroot : -(orderedRoots (η q)).1.2 = u (τ q)^2 := by
      change -(orderedRoots (companionPhase (foldPhase (γ (τ q))))).1.2 = _
      have horder : (foldPhase (γ (τ q))).1.2 < (foldPhase (γ (τ q))).1.1 := by
        change -(u (τ q))^2 < (γ (τ q)).1.1
        exact (neg_nonpos.mpr (sq_nonneg _)).trans_lt hx
      rw [roots_companion _ horder]
      change -(-(u (τ q))^2) = _
      ring
    change (u (τ q)/τ q)^6 / (physicalClock u (τ q)/(τ q)^3)^2 = _
    rw [hT,hroot,div_pow,div_pow,mul_pow,hs2,one_mul]
    field_simp
  · intro N hN hNpos hNc
    let d : ℝ × ℝ := (1,-a)
    let v := fun q => (σ*τ q) • (hamiltonianField (originalHamiltonian c) (η q)).1
    have he : σ • ((2 : ℝ) • d) = (2 : ℝ) • (σ • d) := by simp [smul_smul, mul_comm]
    rw [he] at hvel
    have hhalf : Tendsto (fun q => (1/2 : ℝ) • v q) (𝓝[>] (0 : ℝ)) (𝓝 (σ • d)) := by
      have hunitScale : (1/2 : ℝ) • ((2 : ℝ) • (σ • d)) = σ • d := by
        rw [smul_smul]
        norm_num
      have hh := hvel.const_smul (1/2 : ℝ)
      rw [hunitScale] at hh
      exact hh
    let v' := fun q => (1/2 : ℝ) • v q
    have hnorm : Tendsto (fun q => N ((η q).1,v' q)) (𝓝[>] (0 : ℝ))
        (𝓝 (N ((-a,0), σ • d))) := hNc.tendsto.comp (hbase.prodMk_nhds hhalf)
    have hNlim : N ((-a,0), σ • d) = N ((-a,0),d) := by rw [hN, hsabs, one_mul]
    rw [hNlim] at hnorm
    have hunit := (hnorm.inv₀ hNpos.ne').smul hhalf
    have hvlim : (N ((-a,0),d))⁻¹ • (σ • d) = σ • unitVelocity N (-a,0) d := by
      simp [unitVelocity, smul_smul, mul_comm]
    rw [hvlim] at hunit
    apply hunit.congr'
    filter_upwards [hpos] with q hq
    let r := (1/2 : ℝ)*(σ*τ q)
    have hr : 0 < r := mul_pos (by norm_num) hq
    have heq : v' q = r • (hamiltonianField (originalHamiltonian c) (η q)).1 :=
      smul_smul _ _ _
    change (N ((η q).1, v' q))⁻¹ • v' q = _
    rw [heq,hN,abs_of_pos hr,smul_smul]
    simp only [unitVelocity, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, η]


private theorem WallProfile.congr {σ : ℝ} {η ζ : ℝ → Phase}
    (h : WallProfile c a σ η) (he : η =ᶠ[𝓝[>] (0 : ℝ)] ζ) :
    WallProfile c a σ ζ := by
  exact ⟨h.momentum.congr' (he.mono fun q hq => by rw [hq]),
    h.cusp.congr' (he.mono fun q hq => by rw [hq]),
    fun N hN hpos hcont =>
      (h.ray N hN hpos hcont).congr' (he.mono fun q hq => by rw [hq])⟩

/-- Every admissible simple wall state determines two unique physical germs.
Either signed lift realizes both germs and gives their sharp endpoint limits. -/
theorem simpleWallReflection (c : ℝ[X]) (E J : ℝ) {a p P : ℝ}
    (ha : 0 < a) (hc : 0 < c.eval 0) (hP : P^2 = 8*c.eval 0)
    (hp : separatedEnergy c a p = a*E-J) :
    ∃ γ b S, PhysicalLift c E J a p P γ b S ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ),
        let u := fun τ => (γ τ).1.2
        t ∈ Ioo (physicalClock u (-b)) (physicalClock u b) ∧ S t ∈ Ioo (-b) b ∧
        (0 < S t ↔ 0 < t) ∧ (S t < 0 ↔ t < 0) ∧
        u (S t) ≠ 0 ∧ HasDerivAt S ((u (S t))^2)⁻¹ t) ∧
      Tendsto (fun τ => physicalClock (fun v => (γ v).1.2) τ / τ^3) (𝓝[≠] (0 : ℝ))
        (𝓝 (c.eval 0/(6*a^2))) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let η := fun q : ℝ => Φ (γ (S (σ*q)))
        OriginalSide c E J a p σ η ∧ WallProfile c a σ η ∧
        (∀ ζ : ℝ → Phase, OriginalSide c E J a p σ ζ →
          ζ =ᶠ[𝓝[>] (0 : ℝ)] η ∧ WallProfile c a σ ζ) := by
  obtain ⟨γ,b,S,hLift,hnear,hSides⟩ := reverse_attachment c E J ha hc hP hp
  have hclock := (liftedLimits hLift ha).2.1
  have he : (-P/(4*a))^2/3 = c.eval 0/(6*a^2) := by
    rw [div_pow, neg_sq, hP]
    field_simp
    ring
  rw [he] at hclock
  refine ⟨γ,b,S,hLift,hnear,hclock,?_⟩
  intro σ hσ
  have hs2 : σ^2 = 1 := by rcases hσ with he | he <;> simp [he]
  obtain ⟨hη,huniq⟩ := hSides σ hs2
  have hProfile := profile hLift ha hP hσ hη hnear
  exact ⟨hη,hProfile,fun ζ hz => ⟨huniq ζ hz,hProfile.congr (huniq ζ hz).symm⟩⟩

/-- An arbitrary ordered original trajectory approaching a zero lower
eigenvalue reaches a finite simple wall, and its unique reflection in physical
time is realized through the exact inverse clock for either signed lift. -/
theorem originalWallReflection (c : ℝ[X]) (E J : ℝ) (hc : 0 < c.eval 0)
    (hdeg : 2 < c.natDegree) (hlc : 0 < c.leadingCoeff)
    {I : Set ℝ} (hIo : IsOpen I) (hI : Convex ℝ I) {η : ℝ → Phase} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hη : ∀ t ∈ I, (η t).1.2 ≠ 0 ∧ 0 < (η t).1.1^2-4*(η t).1.2 ∧
      HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t ∧
      originalHamiltonian c (η t) = E ∧ F c (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 = J)
    (happroach : ApproachesZero I (fun t => (orderedRoots (η t)).1.2)) :
    ∃ T a p : ℝ, IsLUB I T ∧ 0 < a ∧ separatedEnergy c a p = a*E-J ∧
      Tendsto (fun t => (orderedRoots (η t)).1.1) (𝓝[<] T) (𝓝 a) ∧
      Tendsto (fun t => (orderedRoots (η t)).1.2) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t => (orderedRoots (η t)).2.1) (𝓝[<] T) (𝓝 p) ∧
      let incoming := fun q => η (T-q)
      OriginalSide c E J a p (-σ) incoming ∧ WallProfile c a (-σ) incoming ∧
      ∃ outgoing : ℝ → Phase, OriginalSide c E J a p σ outgoing ∧
        WallProfile c a σ outgoing ∧
        (∀ ζ, OriginalSide c E J a p σ ζ → ζ =ᶠ[𝓝[>] (0 : ℝ)] outgoing) ∧
        ∀ P : ℝ, P^2 = 8*c.eval 0 →
          ∃ γ b S, PhysicalLift c E J a p P γ b S ∧
            Tendsto (fun τ => physicalClock (fun v => (γ v).1.2) τ / τ^3) (𝓝[≠] (0 : ℝ))
              (𝓝 (c.eval 0/(6*a^2))) ∧
            (∀ᶠ q in 𝓝[>] (0 : ℝ),
              let t := -σ*q
              let u := fun τ => (γ τ).1.2
              t ∈ Ioo (physicalClock u (-b)) (physicalClock u b) ∧
              S t ∈ Ioo (-b) b ∧ 0 < -σ*S t ∧ u (S t) ≠ 0 ∧
              HasDerivAt S ((u (S t))^2)⁻¹ t ∧ incoming q = Φ (γ (S t))) ∧
            outgoing =ᶠ[𝓝[>] (0 : ℝ)] fun q => Φ (γ (S (σ*q))) := by
  obtain ⟨T,a,p,hT,ha,hwall,hx,hy,hp,hin⟩ :=
    originalEndpoint c E J hc hdeg hlc hIo hI hσ hη happroach
  have hneg : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with he | he <;> simp [he]
  have hσn : -σ ≠ 0 := by rcases hneg with he | he <;> simp [he]
  let P₀ := Real.sqrt (8*c.eval 0)
  have hP₀ : P₀^2 = 8*c.eval 0 := Real.sq_sqrt (by positivity)
  obtain ⟨γ₀,b₀,S₀,_,_,_,hSides₀⟩ := simpleWallReflection c E J ha hc hP₀ hwall
  obtain ⟨hout,houtProf,huniq⟩ := hSides₀ σ hσ
  have hinProf := ((hSides₀ (-σ) hneg).2.2 _ hin).2
  refine ⟨T,a,p,hT,ha,hwall,hx,hy,hp,hin,hinProf,_,hout,houtProf,
    fun ζ hz => (huniq ζ hz).1,?_⟩
  intro P hP
  obtain ⟨γ,b,S,hLift,hnear,hclock,hSides⟩ := simpleWallReflection c E J ha hc hP hwall
  have hinEq := ((hSides (-σ) hneg).2.2 _ hin).1
  refine ⟨γ,b,S,hLift,hclock,?_,((hSides σ hσ).2.2 _ hout).1⟩
  filter_upwards [(outward_tendsto hσn).eventually hnear,hinEq,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hd he hq
  have hq' := mem_Ioi.mp hq
  have hpos : 0 < -σ*S (-σ*q) := by
    rcases hneg with hs | hs
    · have ht : 0 < -σ*q := by simpa [hs] using hq'
      simpa [hs] using hd.2.2.1.mpr ht
    · have ht : -σ*q < 0 := by simpa [hs] using hq'
      simpa [hs] using hd.2.2.2.1.mpr ht
  exact ⟨hd.1,hd.2.1,hpos,hd.2.2.2.2.1,hd.2.2.2.2.2,he⟩


section
variable (c : ℝ[X]) (E J : ℝ)

/-- Change the sign of the lifted root and its canonical conjugate together. -/
def flipSheet : Phase →L[ℝ] Phase :=
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  let d := f.prod (-g)
  (d.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
    (d.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))

@[simp] private theorem flipSheet_apply (s : Phase) :
    flipSheet s = ((s.1.1,-s.1.2),(s.2.1,-s.2.2)) := rfl

private theorem Φ_flipSheet (s : Phase) : Φ (flipSheet s) = Φ s := by
  have he : foldPhase (flipSheet s) = foldPhase s := by
    simp only [flipSheet_apply, foldPhase, neg_sq, mul_neg]
    rw [neg_div, div_neg, neg_neg]
  exact congrArg companionPhase he

private theorem field_flipSheet (s : Phase) (hx : 0 < s.1.1) :
    liftedField c E (flipSheet s) = flipSheet (liftedField c E s) := by
  let G := liftedHamiltonian c E
  have hd : 0 < s.1.1+s.1.2^2 := by positivity
  have hG' : DifferentiableAt ℝ G (flipSheet s) := by
    apply (analytic_liftedHamiltonian c E _ _ _).differentiableAt
    · exact hx.ne'
    · simpa only [flipSheet_apply, neg_sq] using hd.ne'
  have hEq : G ∘ flipSheet = G := by
    funext q
    simp [G, liftedHamiltonian, K]
  have hline (v : Phase) : fderiv ℝ G (flipSheet s) (flipSheet v) = fderiv ℝ G s v := by
    have h := (hG'.hasFDerivAt.comp s flipSheet.hasFDerivAt).fderiv
    change fderiv ℝ (G ∘ flipSheet) s = _ at h
    rw [hEq] at h
    have hv := congrArg (fun A : Phase →L[ℝ] ℝ => A v) h
    change fderiv ℝ G s v = fderiv ℝ G (flipSheet s) (flipSheet v) at hv
    exact hv.symm
  let ex : Phase := ((1,0),(0,0))
  let eu : Phase := ((0,1),(0,0))
  let ep : Phase := ((0,0),(1,0))
  let eP : Phase := ((0,0),(0,1))
  have h1 : flipSheet ex = ex := by simp [ex]
  have h2 : flipSheet eu = -eu := by simp [eu]
  have h3 : flipSheet ep = ep := by simp [ep]
  have h4 : flipSheet eP = -eP := by simp [eP]
  have hEx := hline ex
  have hEu := hline eu
  have hEp := hline ep
  have hEP := hline eP
  rw [h1] at hEx
  rw [h2, map_neg, neg_eq_iff_eq_neg] at hEu
  rw [h3] at hEp
  rw [h4, map_neg, neg_eq_iff_eq_neg] at hEP
  change ((fderiv ℝ G (flipSheet s) ep, fderiv ℝ G (flipSheet s) eP),
      (-fderiv ℝ G (flipSheet s) ex, -fderiv ℝ G (flipSheet s) eu)) =
    flipSheet ((fderiv ℝ G s ep, fderiv ℝ G s eP), (-fderiv ℝ G s ex, -fderiv ℝ G s eu))
  rw [hEx, hEu, hEp, hEP, flipSheet_apply]

/-- Independent lifts with opposite signed wall momenta agree by the sheet
involution in regularized time. Their physical clocks, inverse clocks and
original companion germs agree locally. -/
theorem signed_lifts_compatible {a p P b₁ b₂ : ℝ} {γ₁ γ₂ : ℝ → Phase} {S₁ S₂ : ℝ → ℝ}
    (ha : 0 < a) (h₁ : PhysicalLift c E J a p P γ₁ b₁ S₁)
    (h₂ : PhysicalLift c E J a p (-P) γ₂ b₂ S₂) :
    γ₂ =ᶠ[𝓝 0] flipSheet ∘ γ₁ ∧
    physicalClock (fun τ => (γ₂ τ).1.2) =ᶠ[𝓝 0] physicalClock (fun τ => (γ₁ τ).1.2) ∧
    S₂ =ᶠ[𝓝 0] S₁ ∧
    Φ ∘ γ₂ ∘ S₂ =ᶠ[𝓝 0] Φ ∘ γ₁ ∘ S₁ := by
  let γ := flipSheet ∘ γ₁
  let A : Phase := ((a,0),(p,-P))
  have hγ0 : γ 0 = A := by simp [γ,h₁.wall,A]
  have hγ20 : γ₂ 0 = A := h₂.wall
  have hnear₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ Ioo (-b₁) b₁ :=
    Ioo_mem_nhds (neg_lt_zero.mpr h₁.radius) h₁.radius
  have hnear₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ Ioo (-b₂) b₂ :=
    Ioo_mem_nhds (neg_lt_zero.mpr h₂.radius) h₂.radius
  have hdγ (τ : ℝ) (ht : τ ∈ Ioo (-b₁) b₁) :
      HasDerivAt γ (liftedField c E (γ τ)) τ := by
    have h := flipSheet.hasFDerivAt.comp_hasDerivAt τ (h₁.lifted τ ht).2.1
    exact h.congr_deriv (field_flipSheet c E (γ₁ τ) (h₁.lifted τ ht).2.2.1).symm
  have h₀₁ := (hdγ 0 ⟨neg_lt_zero.mpr h₁.radius,h₁.radius⟩).continuousAt
  have h₀₂ := (h₂.lifted 0 ⟨neg_lt_zero.mpr h₂.radius,h₂.radius⟩).2.1.continuousAt
  obtain ⟨K,U,hU,hLip⟩ := (liftedField_smooth c E A ha).exists_lipschitzOnWith
  have hU₁ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U := h₀₁.eventually (hγ0.symm ▸ hU)
  have hU₂ : ∀ᶠ t in 𝓝 (0 : ℝ), γ₂ t ∈ U := h₀₂.eventually (hγ20.symm ▸ hU)
  have he : γ₂ =ᶠ[𝓝 (0 : ℝ)] γ := ODE_solution_unique_of_eventually
    (v := fun _ => liftedField c E) (s := fun _ => U) (Eventually.of_forall fun _ => hLip)
    ((hnear₂.mono fun t ht => (h₂.lifted t ht).2.1).and hU₂)
    ((hnear₁.mono hdγ).and hU₁) (hγ20.trans hγ0.symm)
  let T₁ := physicalClock (fun τ => (γ₁ τ).1.2)
  let T₂ := physicalClock (fun τ => (γ₂ τ).1.2)
  have hT : T₂ =ᶠ[𝓝 (0 : ℝ)] T₁ := by
    obtain ⟨ε,hε,hsub⟩ := Metric.eventually_nhds_iff.mp he
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with τ hτ
    change (∫ v in 0..τ, (γ₂ v).1.2^2) = ∫ v in 0..τ, (γ₁ v).1.2^2
    apply intervalIntegral.integral_congr
    intro v hv
    have hτ' : τ ∈ Ioo (-ε) ε := by rwa [Real.ball_eq_Ioo,zero_sub,zero_add] at hτ
    have hv' : v ∈ Ioo (-ε) ε := (ordConnected_Ioo : OrdConnected (Ioo (-ε) ε)).uIcc_subset
      ⟨neg_lt_zero.mpr hε,hε⟩ hτ' hv
    have hdist : dist v 0 < ε := by
      change v ∈ Metric.ball (0 : ℝ) ε
      rwa [Real.ball_eq_Ioo,zero_sub,zero_add]
    change (γ₂ v).1.2^2 = (γ₁ v).1.2^2
    rw [hsub hdist]
    simp [γ]
  have hnearT₁ : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (T₁ (-b₁)) (T₁ b₁) :=
    Ioo_mem_nhds h₁.lower h₁.upper
  have hnearT₂ : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (T₂ (-b₂)) (T₂ b₂) :=
    Ioo_mem_nhds h₂.lower h₂.upper
  have hSc₂ : ContinuousAt S₂ 0 := h₂.inverse_continuous.continuousAt hnearT₂
  have hS₂ : Tendsto S₂ (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [h₂.inverse_zero] using hSc₂.tendsto
  have hS : S₂ =ᶠ[𝓝 (0 : ℝ)] S₁ := by
    filter_upwards [hnearT₁,hnearT₂,hS₂.eventually hT,hS₂.eventually hnear₁] with t ht₁ ht₂ ht hdom
    have h := h₂.clock_inverse t ht₂
    change T₂ (S₂ t) = t at h
    rw [ht] at h
    have hh := h₁.inverse_clock (S₂ t) hdom
    change S₁ (T₁ (S₂ t)) = S₂ t at hh
    rw [h] at hh
    exact hh.symm
  refine ⟨he,hT,hS,?_⟩
  filter_upwards [hS,hS₂.eventually he] with t ht heq
  change Φ (γ₂ (S₂ t)) = Φ (γ₁ (S₁ t))
  rw [heq]
  exact (Φ_flipSheet _).trans (congrArg (Φ ∘ γ₁) ht)

end

end

end D5.S3.Geometry.Nijenhuis.WallReflection
