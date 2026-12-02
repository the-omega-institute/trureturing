/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/SignedEightLabelBudget
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/SignedEightLabelBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transports the sharp eight-label stochastic recorder bound and its affine witness to original Born partial transpose. -/

import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.MarkedRecorderProfile
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.BudgetRoundTransfer
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.AffineBudgetOrbit

open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)

noncomputable section
universe ua uc ux uy uf
variable {A : Type ua} {C : Type uc} {X : Type ux} {Y : Type uy} [AddCommGroup A] [AddCommGroup C] [AddCommGroup X] [AddCommGroup Y]
  [Module K C] [Module K Y] [FiniteDimensional K Y]
  [Fintype A] [Fintype C] [Fintype X] [Fintype Y]

/-- Uniform eight-label analytical upper for original occupied physical branches. -/
def sameMaskBudgetUpper (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X) : Prop :=
  letI : Fintype (X →+ K) := homFinite X
  letI : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  letI : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (Dual K H) := dualFinite (↥H)
  letI : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  ∀ (F : Type uf) [Fintype F] [Nonempty F], Fintype.card F * 8 ≤ Fintype.card H →
    ∀ r : F→C×C→ℝ, (∀ f p, 0 ≤ r f p ∧ r f p ≤ 1) → (∀ p, ∑ f,r f p=1) →
    ∃ f, 0 < rawFlagProb M (r f) ∧
      let N := partialTranspose (actualBornRecord M (r f))
      ((CFC.sqrt (Nᴴ*N)).trace).re ≤
        (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ) *
          (9*(Fintype.card (Dual K H):ℝ)/32)

set_option maxHeartbeats 1500000 in
private theorem same_mask_original_budget_upper (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X)
    (hfull : sameMaskFullRange.{ua,uc,ux,uy,uf} M e b) : sameMaskBudgetUpper.{ua,uc,ux,uy,uf} M e b := by
  let _ : Fintype (X →+ K) := homFinite X
  let _ : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  let T : (C×C) →+ H := residualPush M e b
  let _ : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype (Dual K H) := dualFinite (↥H)
  let _ : Fintype ↥T.ker := Fintype.ofFinite _
  let _ : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  unfold sameMaskBudgetUpper
  dsimp only
  intro F hF hnF hsize r h0 h1
  let profile (f : F) := (rawFlagProb M (r f), flaggedContribution M (r f))
  have h := hfull F profile
  obtain ⟨q,hq,hn,hprof⟩ := h.mp ⟨r,h0,h1,fun _=>rfl⟩
  obtain ⟨f,hf,hbound⟩ := DAG.AnalyticWalsh.analytic_worst_branch hsize q hq hn
  have hP := congrArg Prod.fst (hprof f)
  have hV := congrArg Prod.snd (hprof f)
  let u := ∑ v : H, q f v
  let L := ∑ l : Dual K H, |∑ v : H, sign (l v)*q f v|
  let D := (Fintype.card H:ℝ)
  let J := (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)
  let c := 9*(Fintype.card (Dual K H):ℝ)/32
  let N := partialTranspose (actualBornRecord M (r f))
  let R := ((CFC.sqrt (Nᴴ*N)).trace).re
  change 0 < u at hf
  change L/u ≤ c at hbound
  change rawFlagProb M (r f) = u/D at hP
  change rawFlagProb M (r f)*R = (J/D)*L at hV
  have hD : 0 < D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hp : 0 < rawFlagProb M (r f) := by rw [hP]; exact div_pos hf hD
  refine ⟨f,hp,?_⟩
  change R ≤ J*c
  have he : R = J*(L/u) := by
    rw [hP] at hV
    apply mul_left_cancel₀ (div_ne_zero hf.ne' hD.ne')
    rw [hV]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left hbound hJ

#print axioms same_mask_original_budget_upper

/-- Attainment by the explicit affine partition lifted to the original raw record.
A residual 5-coordinate chart is a sufficient constructor, not a Bell-state premise. -/
def sameMaskBudgetAttains (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X) : Prop :=
  letI : Fintype (X →+ K) := homFinite X
  letI : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  letI : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (Dual K H) := dualFinite (↥H)
  letI : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  ∀ (W : Type uf) [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W],
    (H ≃ₗ[K] DAG.AnalyticWalsh.Vfive × W) →
    ∃ r : (Fin 4 × W)→C×C→ℝ, (∀ f p, 0 ≤ r f p ∧ r f p ≤ 1) ∧ (∀ p, ∑ f,r f p=1) ∧
    (∀ f, rawFlagProb M (r f) = 8/(Fintype.card H:ℝ) ∧
      let N := partialTranspose (actualBornRecord M (r f))
      ((CFC.sqrt (Nᴴ*N)).trace).re =
        (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ) *
          (9*(Fintype.card (Dual K H):ℝ)/32))

set_option maxHeartbeats 2000000 in
private theorem same_mask_original_budget_attains (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X)
    (hfull : sameMaskFullRange.{ua,uc,ux,uy,uf} M e b) :
    sameMaskBudgetAttains.{ua,uc,ux,uy,uf} M e b := by
  let _ : Fintype (X →+ K) := homFinite X
  let _ : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  let _ : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype (Dual K H) := dualFinite (↥H)
  let _ : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  unfold sameMaskBudgetAttains
  dsimp only
  intro W _ _ _ _ chart
  let V₅ := DAG.AnalyticWalsh.Vfive
  let _ : Fintype (Dual K W) := dualFinite W
  let _ : Fintype (Dual K V₅) := dualFinite V₅
  let _ : Fintype (Dual K (V₅ × W)) := dualFinite _
  let F := Fin 4 × W
  let q (f : F) (v : H) := DAG.AnalyticWalsh.affineLaw f (chart v)
  obtain ⟨hbin, hqn, hsum⟩ := DAG.AnalyticWalsh.affine_budget_attains (W:=W)
  have hq (f : F) (v : H) : 0 ≤ q f v ∧ q f v ≤ 1 := by
    rcases hbin f (chart v) with hv|hv <;> simp [q,hv]
  have hn (v : H) : ∑ f,q f v = 1 := hqn (chart v)
  let E := chart.dualMap.toEquiv
  have hmass (f : F) : (∑ v : H,q f v) = 8 :=
    (Equiv.sum_comp chart.toEquiv (DAG.AnalyticWalsh.affineLaw f)).trans (hsum f).1
  have hnorm (f : F) : (∑ l : Dual K H, |∑ v : H,sign (l v)*q f v|) =
      (Fintype.card (Dual K H):ℝ)*(9/4) := by
    rw [← Equiv.sum_comp E (fun (l : Dual K H) => |∑ v : H,sign (l v)*q f v|)]
    have hr (l : Dual K (V₅ × W)) :
        (∑ v : H,sign ((E l) v)*q f v) =
          ∑ z : V₅×W,sign (l z)*DAG.AnalyticWalsh.affineLaw f z :=
      Equiv.sum_comp chart.toEquiv (fun z => sign (l z)*DAG.AnalyticWalsh.affineLaw f z)
    simp_rw [hr]
    rw [← Fintype.card_congr E]
    exact (hsum f).2
  let D := (Fintype.card H:ℝ)
  let J := (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)
  let C₀ := (Fintype.card (Dual K H):ℝ)
  let profile (_ : F) := (8/D,(J/D)*(C₀*(9/4)))
  obtain ⟨r,hr,hp,hprof⟩ := (hfull F profile).mpr ⟨q,hq,hn,by
    intro f
    change (8/D, (J/D)*(C₀*(9/4))) =
      ((∑ v : H,q f v)/D, (J/D)* (∑ l : Dual K H, |∑ v : H,sign (l v)*q f v|))
    rw [hmass,hnorm]⟩
  refine ⟨r,hr,hp,?_⟩
  intro f
  have hP := congrArg Prod.fst (hprof f)
  have hV := congrArg Prod.snd (hprof f)
  let N := partialTranspose (actualBornRecord M (r f))
  let R := ((CFC.sqrt (Nᴴ*N)).trace).re
  change 8/D = rawFlagProb M (r f) at hP
  change (J/D)*(C₀*(9/4)) = rawFlagProb M (r f)*R at hV
  refine ⟨hP.symm,?_⟩
  change R = J*(9*C₀/32)
  have hD : 0 < D := by dsimp [D]; positivity
  rw [← hP] at hV
  apply mul_left_cancel₀ (div_ne_zero (by norm_num : (8:ℝ) ≠ 0) hD.ne')
  rw [← hV]
  field_simp
  ring

#print axioms same_mask_original_budget_attains

open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonStateActions (SignedMarkedChart)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.SignedBouquetMomentReconstruction (signedBilin)

def chartAtRankFive {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : 5 ≤ Module.finrank K V) :
    V ≃ₗ[K] DAG.AnalyticWalsh.Vfive × (Fin (Module.finrank K V-5) → K) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega)

/-- The verified residual space supplies a five-coordinate chart whenever
its rank is at least five, without any additional physical premise. -/
def sameMaskRankChart (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X) : Prop :=
  letI : Fintype (X →+ K) := homFinite X
  let H := residualImage M e b
  5 ≤ Module.finrank K H →
    Nonempty (H ≃ₗ[K] DAG.AnalyticWalsh.Vfive × (Fin (Module.finrank K H-5) → K))

set_option maxHeartbeats 1600000 in
private theorem sameMaskRankChart_holds (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X) :
    sameMaskRankChart M e b := by
  let _ : Fintype (X →+ K) := homFinite X
  let H := residualImage M e b
  change 5 ≤ Module.finrank K H →
    Nonempty (H ≃ₗ[K] DAG.AnalyticWalsh.Vfive × (Fin (Module.finrank K H-5) → K))
  intro h
  exact ⟨chartAtRankFive (V:=↥H) h⟩

/-- Exact eight-label recorder optimum in the nondegenerate phase-only signed
mask: every stochastic law is bounded at some occupied branch, and any supplied residual chart with five designated coordinates yields a
simultaneous attaining affine partition. -/
theorem signed_mask_original_eight_label_budget
    {Z : Type ua} {I : Type uc} [Fintype I] [DecidableEq I]
    {G A alt : Z → Z} {support : I → Z → Prop}
    (W : SignedMarkedChart G A alt I support) (S : Finset I)
    (hp : Function.Bijective (mask (signedBilin W.ports.a W.ports.b W.twist) S).P)
    (hiso : ∀ r s, (mask (signedBilin W.ports.a W.ports.b W.twist) S).Q
      (shift _ hp r) s=0) :
    let M := mask (signedBilin W.ports.a W.ports.b W.twist) S
    let X := (shiftLin M hp).range
    ∃ (Y : Submodule K (Bits S)) (e : X×Y ≃+ Bits S) (b : Bits Sᶜ →+ X),
      Function.Surjective b ∧ (∀ r, shift M hp r=e (b r,0)) ∧
      (∀ x s, M.Q (e (x,0)) s=0) ∧ sameMaskProfile M e b ∧
      sameMaskFullRange.{uc,uc,uc,uc,uf} M e b ∧
      sameMaskBudgetUpper.{uc,uc,uc,uc,uf} M e b ∧
      sameMaskBudgetAttains.{uc,uc,uc,uc,0} M e b ∧ sameMaskRankChart M e b := by
  let M := mask (signedBilin W.ports.a W.ports.b W.twist) S
  let X := (shiftLin M hp).range
  obtain ⟨Y,e,b,hb,hh,hQ,hP,hR⟩ := signed_mask_actual_profile_range.{ua,uc,uf} W S hp hiso
  have hr0 : sameMaskFullRange.{uc,uc,uc,uc,0} M e b := checked_mask_full_range M hp e b hh hQ
  exact ⟨Y,e,b,hb,hh,hQ,hP,hR,same_mask_original_budget_upper M e b hR,
    same_mask_original_budget_attains M e b hr0,sameMaskRankChart_holds M e b⟩

#print axioms signed_mask_original_eight_label_budget
end
end DAG.RibbonMaskTransport
