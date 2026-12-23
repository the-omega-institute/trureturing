/- GID: D5/S3/Geometry/Nijenhuis/OriginalInput
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/OriginalInput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reflection from cofinal lower-root approach in the original real Hamiltonian domain. -/

import D5.S3.Geometry.Nijenhuis.Conservation
import D5.S3.Geometry.Nijenhuis.CofinalTail

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The full real companion equations supply the hypotheses for reflection at the lower zero eigenvalue. -/

open Polynomial Set Filter
open scoped Topology
open D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open D5.S3.Geometry.Nijenhuis.ReverseAttachment
open D5.S3.Geometry.Nijenhuis.OrderedEndpoint
open D5.S3.Geometry.Nijenhuis.WallReflection

open D5.S3.Geometry.Nijenhuis.Conservation
open D5.S3.Geometry.Nijenhuis.CofinalTail

namespace D5.S3.Geometry.Nijenhuis.OriginalInput

noncomputable section

variable {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ}

private abbrev discriminant (s : Phase) := s.1.1^2 - 4*s.1.2
private abbrev lower (s : Phase) := (orderedRoots s).1.2
private abbrev normal (s : Phase) := (orderedRoots s).2.2

private theorem exists_later {I : Set ℝ} (ho : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    ∃ u ∈ I, t < u := by
  obtain ⟨l, b, htb, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds ht)
  obtain ⟨u, htu, hub⟩ := exists_between htb.2
  exact ⟨u, hsub ⟨htb.1.trans htu, hub⟩, htu⟩

private theorem discriminant_deriv (c : ℝ[X]) {η : ℝ → Phase} {σ t : ℝ}
    (hz : (η t).1.2 ≠ 0)
    (hd : HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t) :
    HasDerivAt (discriminant ∘ η)
      (σ * (-4*(η t).2.1 - 2*(η t).1.1*(η t).2.2)) t := by
  have hw : HasDerivAt (fun u => (η u).1.1) (σ*(η t).2.2) t := by
    have h : HasDerivAt (fun u => (η u).1.1)
        (σ*(hamiltonianField (originalHamiltonian c) (η t)).1.1) t := hd.fst.fst
    rwa [configurationField c (η t) hz] at h
  have hz' : HasDerivAt (fun u => (η u).1.2) (σ*((η t).2.1+(η t).1.1*(η t).2.2)) t := by
    have h : HasDerivAt (fun u => (η u).1.2)
        (σ*(hamiltonianField (originalHamiltonian c) (η t)).1.2) t := hd.fst.snd
    rwa [configurationField c (η t) hz] at h
  change HasDerivAt (fun u => (η u).1.1^2 - 4*(η u).1.2) _ t
  convert (hw.pow 2).sub (hz'.const_mul 4) using 1
  simp
  ring

private theorem strict_near_small_lower (c : ℝ[X]) {I : Set ℝ} (ho : IsOpen I)
    {η : ℝ → Phase} {σ t : ℝ} (hσ : σ ≠ 0) (ht : t ∈ I)
    (hreal : ∀ u ∈ I, 0 ≤ discriminant (η u))
    (hz : (η t).1.2 ≠ 0) (hr : normal (η t) ≠ 0)
    (hd : HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t) :
    0 < discriminant (η t) := by
  by_contra! h
  have he : discriminant (η t) = 0 := le_antisymm h (hreal t ht)
  have hloc : IsLocalMin (discriminant ∘ η) t := by
    change ∀ᶠ u in 𝓝 t, discriminant (η t) ≤ discriminant (η u)
    filter_upwards [ho.mem_nhds ht] with u hu
    simpa [Function.comp_def, he] using hreal u hu
  have hine : σ * (-4*(η t).2.1 - 2*(η t).1.1*(η t).2.2) = 0 :=
    hloc.hasDerivAt_eq_zero (discriminant_deriv c hz hd)
  have hr' : normal (η t) = - (η t).2.1 + (-(η t).1.1/2)*(η t).2.2 := by
    unfold normal orderedRoots
    rw [show (η t).1.1^2 - 4*(η t).1.2 = 0 from he, Real.sqrt_zero]
    simp
  apply hr
  rw [hr']
  have := (mul_eq_zero.mp hine).resolve_left hσ
  linarith

private theorem lower_deriv (c : ℝ[X]) {η : ℝ → Phase} {σ t : ℝ}
    (hz : (η t).1.2 ≠ 0) (hdisc : 0 < discriminant (η t))
    (hd : HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t) :
    HasDerivAt (lower ∘ η) (-(σ * normal (η t)) / Real.sqrt (discriminant (η t))) t := by
  have hw : HasDerivAt (fun u => (η u).1.1) (σ*(η t).2.2) t := by
    have h : HasDerivAt (fun u => (η u).1.1)
        (σ*(hamiltonianField (originalHamiltonian c) (η t)).1.1) t := hd.fst.fst
    rwa [configurationField c (η t) hz] at h
  have hs := (discriminant_deriv c hz hd).sqrt hdisc.ne'
  change HasDerivAt (fun u => (-(η u).1.1 - Real.sqrt (discriminant (η u)))/2) _ t
  convert (hw.neg.sub hs).div_const 2 using 1
  · rfl
  · unfold normal orderedRoots
    simp only [Function.comp_apply]
    field_simp [(Real.sqrt_pos.2 hdisc).ne']
    ring

/-- The original equations and arbitrarily late lower-zero visits give the two
fixed levels and a final strictly ordered interval carrying the witnessed limit. -/
theorem ordered_input_from_cofinal
    (hc : 0 < a₀) {I : Set ℝ} (ho : IsOpen I) (hI : Convex ℝ I)
    {η : ℝ → Phase} {σ s : ℝ} (hσ : σ ≠ 0) (hs : s ∈ I)
    (hη : ∀ t ∈ I, (η t).1.2 ≠ 0 ∧ 0 ≤ discriminant (η t) ∧
      HasDerivAt η (σ • hamiltonianField
        (originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅)) (η t)) t)
    (hvisit : ∀ ε > 0, ∀ s ∈ I, ∃ t ∈ I, s ≤ t ∧ |lower (η t)| < ε) :
    let c := quintic a₀ a₁ a₂ a₃ a₄ a₅
    let E := originalHamiltonian c (η s)
    let J := F c (η s).1.1 (η s).1.2 (η s).2.1 (η s).2.2
    ∃ u ∈ I, (∀ t ∈ I ∩ Ioi u, (η t).1.2 ≠ 0 ∧ 0 < discriminant (η t) ∧
      HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t ∧
      originalHamiltonian c (η t) = E ∧
      F c (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 = J) ∧
      ApproachesZero (I ∩ Ioi u) (lower ∘ η) := by
  dsimp only
  let c := quintic a₀ a₁ a₂ a₃ a₄ a₅
  let E := originalHamiltonian c (η s)
  let J := F c (η s).1.1 (η s).1.2 (η s).2.1 (η s).2.2
  let y := lower ∘ η
  let r := normal ∘ η
  have hlevel := levels_of_hamiltonian_equation a₀ a₁ a₂ a₃ a₄ a₅ ho hI.isPreconnected
    (fun t ht => ⟨(hη t ht).1, (hη t ht).2.2⟩) hs
  let num := fun v : ℝ => c.eval v + J*v - E*v^2
  have hnum : 0 < num 0 := by simpa [num, c, quintic] using hc
  have hcont : Continuous num := by unfold num; fun_prop
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds hnum))
  have hne (t : ℝ) (ht : t ∈ I) : y t ≠ 0 := by
    have hp : (orderedRoots (η t)).1.1 * y t = (η t).1.2 := by
      have h := Real.sq_sqrt (hη t ht).2.1
      dsimp [y, lower, orderedRoots, discriminant] at *
      nlinarith only [h]
    exact (mul_ne_zero_iff.mp (hp ▸ (hη t ht).1)).2
  have hsml (t : ℝ) (ht : t ∈ I) (hy : |y t| < δ) :
      r t ≠ 0 ∧ 0 < discriminant (η t) := by
    have he := lower_root_level a₀ a₁ a₂ a₃ a₄ a₅ (η t) (hη t ht).2.1 (hη t ht).1
    change -y t * (r t)^2 =
      2 * (c.eval (y t) + F c (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 * y t -
        originalHamiltonian c (η t) * (y t)^2) at he
    rw [(hlevel t ht).1, (hlevel t ht).2] at he
    change -y t * (r t)^2 = 2 * num (y t) at he
    have hpos : 0 < num (y t) := hsmall (by simpa [Real.dist_eq] using hy)
    have hr : r t ≠ 0 := by intro hz; rw [hz] at he; nlinarith
    exact ⟨hr, strict_near_small_lower c ho hσ ht (fun u hu => (hη u hu).2.1)
      (hη t ht).1 hr (hη t ht).2.2⟩
  have hyc : ContinuousOn y I := by
    have hv : ContinuousOn η I := fun t ht => (hη t ht).2.2.continuousAt.continuousWithinAt
    have hl : Continuous lower := by unfold lower orderedRoots; fun_prop
    exact hl.comp_continuousOn hv
  have htail := witnessed_tail_of_cofinal hI hyc hne hδ
    (fun t ht hclose => by
      obtain ⟨hr, hd⟩ := hsml t ht hclose
      exact ⟨_, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hσ hr))
        (Real.sqrt_pos.2 hd).ne', lower_deriv c (hη t ht).1 hd (hη t ht).2.2⟩)
    hvisit ⟨s, hs⟩
  obtain ⟨u, hu, hnear⟩ := htail δ hδ
  refine ⟨u, hu, ?_, ?_⟩
  · intro t ht
    obtain ⟨hz, _, hderiv⟩ := hη t ht.1
    exact ⟨hz, (hsml t ht.1 (hnear t ht.1 ht.2.le)).2, hderiv, hlevel t ht.1⟩
  · intro ε he
    obtain ⟨v, hv, hclose⟩ := htail ε he
    have hm : max u v ∈ I := max_rec' (· ∈ I) hu hv
    obtain ⟨w, hw, hmw⟩ := exists_later ho hm
    exact ⟨w, ⟨hw, (le_max_left _ _).trans_lt hmw⟩, fun t ht hwt =>
      hclose t ht.1 ((le_max_right _ _).trans (hmw.le.trans hwt))⟩

/-- The reviewed reflection conclusions follow from the original equations and
cofinal lower-root visits, even on the closed real companion domain. -/
private theorem original_reflection_from_cofinal
    (hc : 0 < a₀) (hdeg : 2 < (quintic a₀ a₁ a₂ a₃ a₄ a₅).natDegree)
    (hlc : 0 < (quintic a₀ a₁ a₂ a₃ a₄ a₅).leadingCoeff)
    {I : Set ℝ} (ho : IsOpen I) (hI : Convex ℝ I)
    {η : ℝ → Phase} {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ I)
    (hη : ∀ t ∈ I, (η t).1.2 ≠ 0 ∧ 0 ≤ discriminant (η t) ∧
      HasDerivAt η (σ • hamiltonianField
        (originalHamiltonian (quintic a₀ a₁ a₂ a₃ a₄ a₅)) (η t)) t)
    (hvisit : ∀ ε > 0, ∀ s ∈ I, ∃ t ∈ I, s ≤ t ∧ |lower (η t)| < ε) :
    let c := quintic a₀ a₁ a₂ a₃ a₄ a₅
    let E := originalHamiltonian c (η s)
    let J := F c (η s).1.1 (η s).1.2 (η s).2.1 (η s).2.2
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
  dsimp only
  have hσ' : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨u, hu, hinput, htail⟩ := ordered_input_from_cofinal hc ho hI hσ' hs hη hvisit
  let c := quintic a₀ a₁ a₂ a₃ a₄ a₅
  have hc' : 0 < c.eval 0 := by simpa [c, quintic] using hc
  obtain ⟨T, a, p, hT, h⟩ := originalWallReflection c _ _ hc' hdeg hlc
    (ho.inter isOpen_Ioi) (hI.inter (convex_Ioi _)) hσ hinput htail
  have hTI : IsLUB I T := by
    have hdom : ∀ t ∈ I, ∃ w ∈ I ∩ Ioi u, t ≤ w := by
      intro t ht
      have hm : max u t ∈ I := max_rec' (· ∈ I) hu ht
      obtain ⟨w, hw, hmw⟩ := exists_later ho hm
      exact ⟨w, ⟨hw, (le_max_left _ _).trans_lt hmw⟩, (le_max_right _ _).trans hmw.le⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨w, hw, htw⟩ := hdom t ht
      exact htw.trans (hT.1 hw)
    · intro k hk
      exact hT.2 (fun t ht => hk ht.1)
  exact ⟨T, a, p, hTI, h⟩

private theorem quintic_repr (c : ℝ[X]) (hm : c.Monic) (hdeg : c.natDegree = 5) :
    c = quintic (c.coeff 0) (c.coeff 1) (c.coeff 2) (c.coeff 3) (c.coeff 4) 1 := by
  have hc₅ : c.coeff 5 = 1 := hdeg ▸ hm.coeff_natDegree
  conv_lhs => rw [c.as_sum_range_C_mul_X_pow, hdeg]
  norm_num [quintic, Finset.sum_range_succ, hc₅]

/-- Problem 16 for the real monic quintic of §4.3. The distinctness and reality of
the roots of the potential polynomial impose no further restriction here. -/
theorem problem16_real (c : ℝ[X]) (hm : c.Monic) (hdeg : c.natDegree = 5)
    (hc : 0 < c.eval 0)
    {I : Set ℝ} (ho : IsOpen I) (hI : Convex ℝ I)
    {η : ℝ → Phase} {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ I)
    (hη : ∀ t ∈ I, (η t).1.2 ≠ 0 ∧ 0 ≤ discriminant (η t) ∧
      HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t)
    (hvisit : ∀ ε > 0, ∀ s ∈ I, ∃ t ∈ I, s ≤ t ∧ |lower (η t)| < ε) :
    let E := originalHamiltonian c (η s)
    let J := F c (η s).1.1 (η s).1.2 (η s).2.1 (η s).2.2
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
  have hrep := quintic_repr c hm hdeg
  have hh : 0 < c.coeff 0 := by rwa [coeff_zero_eq_eval_zero]
  have hd : 2 < c.natDegree := by omega
  have hl : 0 < c.leadingCoeff := by rw [hm.leadingCoeff]; norm_num
  rw [hrep] at hd hl hη ⊢
  exact original_reflection_from_cofinal hh hd hl ho hI hσ hs hη hvisit

end

end D5.S3.Geometry.Nijenhuis.OriginalInput
