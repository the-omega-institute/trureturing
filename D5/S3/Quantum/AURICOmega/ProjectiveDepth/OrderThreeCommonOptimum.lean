/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/OrderThreeCommonOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact one-probe depth optimum for a common group of order three. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

/-!
Omega original.

A common group of order three meets every right residue exactly once.
Its relative orientation fixes which pairs of side residues have one likelihood.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.OrderThreeCommonOptimum

private theorem residueWeight_neg (p : ℝ) (j : ZMod 3) :
    residueWeight p (-j) = residueWeight p j := by
  simp [residueWeight]

private theorem orientedSum_pos (p : ℝ) (x : ZMod 3) :
    (∑ d : ZMod 3, residueWeight p (x+d) * residueWeight p d) =
    if x = 0 then (p^2+(1-p)^2/2)/16 else (1-(p^2+(1-p)^2/2))/32 := by
  have each : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide +kernel
  have hZ : (univ : Finset (ZMod 3)) = {0,1,2} := by decide +kernel
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h1₂ : (1 : ZMod 3) + 2 = 0 := by decide
  have h2₁ : (2 : ZMod 3) + 1 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  rw [hZ]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h01,h02,h12,or_self,not_false_eq_true]
  rcases each x with hx | hx | hx <;> rw [hx] <;>
    simp [residueWeight,h01,h02,Ne.symm h01,Ne.symm h02,h11,h1₂,h2₁,h22] <;> ring

/-- Every orientation gives the same likelihood on the zero and nonzero residue differences. -/
theorem orientedResidueSum (p : ℝ) (x σ : ZMod 3) (hσ : σ = 1 ∨ σ = -1) :
    (∑ d : ZMod 3, residueWeight p (x+σ*d) * residueWeight p d) =
    if x = 0 then (p^2+(1-p)^2/2)/16 else (1-(p^2+(1-p)^2/2))/32 := by
  rcases hσ with hσ | hσ
  · simpa only [hσ,one_mul] using orientedSum_pos p x
  · rw [hσ]
    have h : (∑ d : ZMod 3, residueWeight p (x + -1*d) * residueWeight p d) =
        ∑ d : ZMod 3, residueWeight p (x+d) * residueWeight p d := by
      simpa only [Equiv.neg_apply,neg_mul,one_mul,residueWeight_neg] using
        Equiv.sum_comp (Equiv.neg (ZMod 3)) (fun d => residueWeight p (x+d)*residueWeight p d)
    exact h.trans (orientedSum_pos p x)

def probeFiberMass (q : ℍ[ℚ]) (w : Side → ℝ) (p : Side × Side) : ℝ :=
  ∑ y : Side × Side, if sameProjectiveClass (probeOutput q p) (probeOutput q y)
    then independentLaw w y else 0

/-- For common group of order three, the complete likelihood depends only on whether the
oriented residue difference vanishes. The choice of orientation is independent of the route. -/
theorem orderThree_probe_fiber_mass {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card = 3) :
    ∃ σ : ZMod 3, (σ = 1 ∨ σ = -1) ∧ ∀ p : Side × Side, ∀ s : ℝ,
      let e := s^2+(1-s)^2/2
      probeFiberMass q (residueWeight s ∘ rotationResidue) p =
        if rotationResidue p.1-σ*rotationResidue p.2 = 0 then e/16 else (1-e)/32 := by
  obtain ⟨σ,hσ,oriented,fiber⟩ := orderThree_probe_fiber_by_right_residue hq hs
  refine ⟨σ,hσ,fun p s => ?_⟩
  let gap := rotationResidue p.1-σ*rotationResidue p.2
  let candidates : Finset (Side × Side) := univ.filter
    (fun y => sameProjectiveClass (probeOutput q p) (probeOutput q y))
  let rightRes (y : Side × Side) := rotationResidue y.2
  let weight := independentLaw (residueWeight s ∘ rotationResidue)
  change (∑ y : Side × Side, if sameProjectiveClass (probeOutput q p) (probeOutput q y) then weight y else 0) = _
  rw [← Finset.sum_filter]
  change (∑ y ∈ candidates, weight y) = _
  rw [← Finset.sum_fiberwise candidates rightRes]
  rw [← orientedResidueSum s gap σ hσ]
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨pt,⟨hp,hr⟩,hu⟩ := fiber p r
  have single : candidates.filter (fun y => rightRes y = r) = {pt} := by
    ext y
    simp only [candidates,mem_filter,mem_univ,true_and,mem_singleton,rightRes]
    exact ⟨hu y,fun same => same.symm ▸ ⟨hp,hr⟩⟩
  rw [single,Finset.sum_singleton]
  have hleft := oriented p pt hp
  rw [hr] at hleft
  have hleft' : rotationResidue pt.1 = gap+σ*r := hleft.trans (by dsimp only [gap]; ring)
  simp only [weight,independentLaw,Function.comp_apply,hleft',hr]

def orientedGap (σ : ZMod 3) (p : Side × Side) : ZMod 3 :=
  rotationResidue p.1 - σ*rotationResidue p.2

private def residueSide (d : ZMod 3) : Finset Side := univ.filter fun x => rotationResidue x = d

/-- The probability that the oriented gap vanishes is the same for either orientation. -/
theorem orientedGap_zero_mass (s : ℝ) (σ : ZMod 3) (hσ : σ = 1 ∨ σ = -1) :
    (∑ p : Side × Side, if orientedGap σ p = 0 then
      independentLaw (residueWeight s ∘ rotationResidue) p else 0) = s^2+(1-s)^2/2 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [orientedGap,independentLaw,Function.comp_apply,sub_eq_zero]
  have hleft (r : Side) :
      (∑ l : Side, if rotationResidue l = σ*rotationResidue r then
        residueWeight s (rotationResidue l) * residueWeight s (rotationResidue r) else 0) =
      4*(residueWeight s (σ*rotationResidue r)*residueWeight s (rotationResidue r)) := by
    rw [← Finset.sum_filter]
    change (∑ l ∈ residueSide (σ*rotationResidue r), _) = _
    calc
      _ = ∑ _l ∈ residueSide (σ*rotationResidue r),
          residueWeight s (σ*rotationResidue r)*residueWeight s (rotationResidue r) := by
        apply Finset.sum_congr rfl
        intro l hl
        have eq : rotationResidue l = σ*rotationResidue r := (mem_filter.mp hl).2
        rw [eq]
      _ = _ := by rw [Finset.sum_const, show (residueSide _).card = 4 from CommonProbeFiber.residue_population _]; norm_num
  simp only [hleft]
  rw [← Finset.sum_fiberwise (univ : Finset Side) rotationResidue]
  have hright (d : ZMod 3) :
      (∑ r ∈ residueSide d,
        4*(residueWeight s (σ*rotationResidue r)*residueWeight s (rotationResidue r))) =
      16*(residueWeight s (σ*d)*residueWeight s d) := by
    calc
      _ = ∑ _r ∈ residueSide d, 4*(residueWeight s (σ*d)*residueWeight s d) := by
        apply Finset.sum_congr rfl
        intro r hr
        have eq : rotationResidue r = d := (mem_filter.mp hr).2
        rw [eq]
      _ = _ := by
        rw [Finset.sum_const, show (residueSide d).card = 4 from CommonProbeFiber.residue_population _]
        simp only [nsmul_eq_mul,Nat.cast_ofNat]
        ring
  change (∑ d : ZMod 3, ∑ r ∈ residueSide d, 4*(residueWeight s (σ*rotationResidue r)*
    residueWeight s (rotationResidue r))) = _
  simp only [hright, ← Finset.mul_sum]
  have he := orientedResidueSum s 0 σ hσ
  simp only [zero_add,ite_true] at he
  rw [he]
  ring

private def observeProbe (q : ℍ[ℚ]) (p : Side × Side) : (ProjectiveReadout ℚ) :=
  rationalEndpoint p q

private theorem probeOutput_eq {q : ℍ[ℚ]} {p y : Side × Side} :
    observeProbe q y = observeProbe q p ↔ sameProjectiveClass (probeOutput q p) (probeOutput q y) := by
  rw [eq_comm]
  constructor
  · intro h
    have hs : probeOutput q p = probeOutput q y ∨ probeOutput q p = -probeOutput q y := Quotient.exact h
    exact decide_eq_true hs
  · intro h
    exact Quotient.sound (show probeOutput q p = probeOutput q y ∨ probeOutput q p = -probeOutput q y from of_decide_eq_true h)

private def readoutMass (q : ℍ[ℚ]) (w : Side → ℝ) (y : (ProjectiveReadout ℚ)) : ℝ := by
  classical
  exact ∑ p : Side × Side, if observeProbe q p = y then independentLaw w p else 0

private theorem readoutMass_observe (q : ℍ[ℚ]) (w : Side → ℝ) (p : Side × Side) :
    readoutMass q w (observeProbe q p) = probeFiberMass q w p := by
  classical
  unfold readoutMass probeFiberMass
  exact Finset.sum_congr rfl fun y _ => by simp only [probeOutput_eq]

private theorem sum_readout_success (q : ℍ[ℚ]) (short long : Side → ℝ) (D : (ProjectiveReadout ℚ) → Bool) :
    successProbability (independentLaw short) (independentLaw long) (observeProbe q) D = by
      classical
      exact (∑ y ∈ univ.image (observeProbe q), if D y then readoutMass q long y else readoutMass q short y)/2 := by
  classical
  unfold successProbability
  apply congrArg (fun v : ℝ => v / 2)
  let summand (p : Side × Side) := if D (observeProbe q p) then independentLaw long p else independentLaw short p
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Side × Side)))
    (t := univ.image (observeProbe q)) (g := observeProbe q) (fun p _ => mem_image_of_mem _ (mem_univ p)) summand]
  apply Finset.sum_congr rfl
  intro y _
  unfold readoutMass
  simp only [← Finset.sum_filter]
  have hh (p : Side × Side) (hp : p ∈ univ.filter (fun p => observeProbe q p = y)) :
      summand p = if D y then independentLaw long p else independentLaw short p := by
    unfold summand
    rw [(mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hh]
  cases h : D y <;> simp [h]

private def gapDecision (q : ℍ[ℚ]) (σ : ZMod 3) (y : (ProjectiveReadout ℚ)) : Bool := by
  classical
  exact decide (∃ p : Side × Side, observeProbe q p = y ∧ orientedGap σ p ≠ 0)

/-- One probe with order-three common group attains the single native optimum at every depth. -/
theorem common_order_three_single_optimal {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card = 3)
    (n : ℕ) :
    let p := zeroResidueMass (n+1)
    let L := 1/2+p*(2-3*p)/4
    (∀ D : (ProjectiveReadout ℚ) → Bool, successProbability (independentLaw oneStepSideLaw)
      (independentLaw (sideLawAfterMore n)) (observeProbe q) D ≤ L) ∧
    ∃ best, successProbability (independentLaw oneStepSideLaw)
      (independentLaw (sideLawAfterMore n)) (observeProbe q) best = L := by
  classical
  let p := zeroResidueMass (n+1)
  let e := p^2+(1-p)^2/2
  let short := oneStepSideLaw
  let long := sideLawAfterMore n
  obtain ⟨σ,hσ,oriented,fiber⟩ := orderThree_probe_fiber_by_right_residue hq hs
  let best := gapDecision q σ
  have bestObserve (a : Side × Side) : best (observeProbe q a) = decide (orientedGap σ a ≠ 0) := by
    unfold best gapDecision
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨b,he,hn⟩ hzero
      have res := oriented a b (probeOutput_eq.mp he)
      have hg : orientedGap σ b = orientedGap σ a := by unfold orientedGap; rw [res]; ring
      exact hn (hg.trans hzero)
    · intro h
      exact ⟨a,rfl,h⟩
  have p0 : 0 ≤ p := (zeroResidueMass_unitInterval (n+1)).1
  have pmax : p ≤ 1/2 := zeroResidueMass_succ_bounds n
  have em : e ≤ 1/2 := by
    have hm := mul_nonneg p0 (show 0 ≤ 2-3*p by linarith)
    dsimp only [e]
    nlinarith only [hm]
  have asWeight (k : ℕ) : sideLawAfterMore k = residueWeight (zeroResidueMass (k+1)) ∘ rotationResidue :=
    funext (sideLawAfterMore_formula k)
  have shortLaw : short = residueWeight 0 ∘ rotationResidue := by
    change sideLawAfterMore 0 = _
    simpa [zeroResidueMass] using asWeight 0
  have longLaw : long = residueWeight p ∘ rotationResidue := asWeight n
  have mass (a : Side × Side) (s : ℝ) :
      probeFiberMass q (residueWeight s ∘ rotationResidue) a =
        if orientedGap σ a = 0 then (s^2+(1-s)^2/2)/16 else (1-(s^2+(1-s)^2/2))/32 := by
    let candidates := univ.filter (fun y : Side × Side => sameProjectiveClass (probeOutput q a) (probeOutput q y))
    let rightRes (y : Side × Side) := rotationResidue y.2
    let weight := independentLaw (residueWeight s ∘ rotationResidue)
    change (∑ y : Side × Side, if sameProjectiveClass (probeOutput q a) (probeOutput q y) then weight y else 0) = _
    rw [← Finset.sum_filter]
    change (∑ y ∈ candidates, weight y) = _
    rw [← Finset.sum_fiberwise candidates rightRes, ← orientedResidueSum s (orientedGap σ a) σ hσ]
    apply Finset.sum_congr rfl
    intro r _
    obtain ⟨z,⟨hz,hr⟩,hu⟩ := fiber a r
    have single : candidates.filter (fun y => rightRes y = r) = {z} := by
      ext y
      simp only [candidates,mem_filter,mem_univ,true_and,mem_singleton,rightRes]
      exact ⟨hu y,fun same => same.symm ▸ ⟨hz,hr⟩⟩
    rw [single,Finset.sum_singleton]
    have hleft := oriented a z hz
    rw [hr] at hleft
    have hleft' : rotationResidue z.1 = orientedGap σ a+σ*r := hleft.trans (by unfold orientedGap; ring)
    simp only [weight,independentLaw,Function.comp_apply,hleft',hr]
  have hbound (D : (ProjectiveReadout ℚ) → Bool) :
      successProbability (independentLaw short) (independentLaw long) (observeProbe q) D ≤
      successProbability (independentLaw short) (independentLaw long) (observeProbe q) best := by
    rw [sum_readout_success, sum_readout_success]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    rw [bestObserve,readoutMass_observe,readoutMass_observe,shortLaw,longLaw,mass,mass]
    by_cases h : orientedGap σ a = 0
    · simp only [h, ite_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      cases hd : D (observeProbe q a) <;> simp only [hd, Bool.false_eq_true, ite_false, ite_true, le_refl]
      change e/16 ≤ _
      norm_num
      linarith only [em]
    · simp only [h, ite_false, ne_eq, not_false_eq_true, decide_true, ite_true]
      cases hd : D (observeProbe q a) <;> simp only [hd, Bool.false_eq_true, ite_false, ite_true, le_refl]
      change _ ≤ (1-e)/32
      norm_num
      linarith only [em]
  have hbest : successProbability (independentLaw short) (independentLaw long) (observeProbe q) best =
      1/2+p*(2-3*p)/4 := by
    have lawMass : (∑ x : Side × Side, independentLaw long x) = 1 := by
      simp only [long,independentLaw,Fintype.sum_prod_type,← Finset.mul_sum,sideLawAfterMore_mass,mul_one]
    have partitionMass : (∑ x : Side × Side, if orientedGap σ x ≠ 0 then independentLaw long x else 0) = 1-e := by
      have split : (∑ x : Side × Side, if orientedGap σ x ≠ 0 then independentLaw long x else 0) =
          (∑ x : Side × Side, independentLaw long x) -
          ∑ x : Side × Side, if orientedGap σ x = 0 then independentLaw long x else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hh : orientedGap σ x = 0 <;> simp [hh]
      rw [split, lawMass,longLaw,orientedGap_zero_mass p σ hσ]
    unfold successProbability
    simp only [bestObserve, decide_eq_true_eq]
    have split : (∑ x : Side × Side, if orientedGap σ x ≠ 0 then independentLaw long x else independentLaw short x) =
        (∑ x : Side × Side, if orientedGap σ x ≠ 0 then independentLaw long x else 0) +
        ∑ x : Side × Side, if orientedGap σ x = 0 then independentLaw short x else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hh : orientedGap σ x = 0 <;> simp [hh]
    rw [split,partitionMass,shortLaw,orientedGap_zero_mass 0 σ hσ]
    dsimp only [e]
    ring
  exact ⟨fun D => (hbound D).trans_eq hbest,⟨best,hbest⟩⟩

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.OrderThreeCommonOptimum
