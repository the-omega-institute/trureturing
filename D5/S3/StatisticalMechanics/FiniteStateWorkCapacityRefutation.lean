/- GID: D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim; result=D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result; claim=D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.claim
   digest: A constant tape has full work capacity and every fixed finite-time engine falls short. -/

module

public import D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
import all D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
import OmegaBuild.Commands

/-! Work capacity and fixed finite-time engines in Merhav's model. -/

compile_only_with_mathlib

public section

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

open scoped BigOperators Matrix

noncomputable section

variable {B R X : Type*}

section LocalStages

variable [Fintype B] [DecidableEq B] {L : ℕ} (S : Fin L → Type*)
variable [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)]

private def liftStages (stages : (r : Fin L) → Ratchet (B × S r)) :
    List (Ratchet (B × ((r : Fin L) → S r))) :=
  (List.finRange L).map fun r =>
    (stages r).lift
      ((Equiv.prodCongr (Equiv.refl B) (Equiv.piSplitAt r S)).trans
        (Equiv.prodAssoc B (S r) ((j : { j // j ≠ r }) → S j)).symm)

end LocalStages

section WorkRate

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {m : ℕ} [Nonempty R] [Fintype R] [DecidableEq R]

/-- The ceiling for the work per symbol is uniform over input prefixes of the fixed engine. -/
private theorem workRate_eventually_le (hm : 0 < m) (hA : 1 < Fintype.card A)
    (stages : List (Ratchet ((Fin m → A) × R))) (a : A)
    (μ : R → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1) :
    ∃ ceiling : ℝ, ceiling < Real.log (Fintype.card A : ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ tape : List (Fin m → A), J₀ ≤ tape.length →
        meanWork (stages.map Ratchet.toCycle) tape (fun _ => a) μ /
          ((m : ℝ) * (tape.length : ℝ)) ≤ ceiling + ε := by
  let M : ℝ := Fintype.card (Fin m → A)
  let bound := M - (M - 1) * cascadeFloor stages
  have hcard : Fintype.card (Fin m → A) = Fintype.card A ^ m := by
    simp
  have hB : 1 < Fintype.card (Fin m → A) := by
    rw [hcard]
    exact one_lt_pow₀ hA hm.ne'
  have hM : M = (Fintype.card A : ℝ) ^ m := by
    simp [M, hcard]
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hb (tape : List (Fin m → A)) :=
    meanWork_le stages tape (fun _ => a) μ hμ hμsum hB
  have hbound : 0 < bound := zero_lt_one.trans_le (hb []).1
  refine ⟨Real.log bound / m, ?_, ?_⟩
  · apply (div_lt_iff₀ hmreal).2
    have hlog := Real.log_lt_log hbound (hb []).2.1
    change Real.log bound < Real.log M at hlog
    rwa [hM, Real.log_pow, mul_comm (m : ℝ)] at hlog
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (Fintype.card R : ℝ) / (ε * m))
    refine ⟨N + 1, fun tape hlen => ?_⟩
    have hNJ : (N : ℝ) ≤ (tape.length : ℝ) := by
      exact_mod_cast (Nat.le_succ N).trans hlen
    have hJ : (0 : ℝ) < tape.length := by
      exact_mod_cast (Nat.zero_lt_succ N).trans_le hlen
    have hsmall := (div_lt_iff₀ (mul_pos hε hmreal)).1 (hN.trans_le hNJ)
    apply (div_le_iff₀ (mul_pos hmreal hJ)).2
    calc
      _ ≤ Real.log (Fintype.card R : ℝ) + (tape.length : ℝ) * Real.log bound :=
        (hb tape).2.2
      _ ≤ (Real.log bound / (m : ℝ) + ε) * ((m : ℝ) * (tape.length : ℝ)) := by
        rw [add_mul, ← mul_assoc (Real.log bound / (m : ℝ)), div_mul_cancel₀ _ hmreal.ne']
        nlinarith only [hsmall]

/-- The ordered Merhav cascade has a separate finite continuous-time generator on each
block and active memory. Every other memory is retained in a cycle. -/
def finiteTimeStages [Nonempty A] {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r) :
    List (Ratchet ((Fin m → A) × ((r : Fin L) → S r))) :=
  liftStages S fun r => (G r).ratchet (τ r) (hτ r)

/-- The physical finite-time engine has an eventual work-rate ceiling strictly below the
log alphabet size, uniformly in the input prefix. -/
private theorem finiteTime_workRate_eventually_le (hm : 0 < m) (hA : 1 < Fintype.card A)
    (a : A) {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r)
    (μ : ((r : Fin L) → S r) → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1) :
    let stages := @finiteTimeStages A _ _ m ⟨a⟩ L S _ _ _ G τ hτ
    ∃ ceiling : ℝ, ceiling < Real.log (Fintype.card A : ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ tape : List (Fin m → A), J₀ ≤ tape.length →
        meanWork (stages.map Ratchet.toCycle) tape (fun _ => a) μ /
          ((m : ℝ) * (tape.length : ℝ)) ≤ ceiling + ε := by
  let _ : Nonempty A := ⟨a⟩
  exact workRate_eventually_le hm hA (finiteTimeStages S G τ hτ) a μ hμ hμsum

/-- The first J aligned blocks of a deterministic one-sided tape. -/
def alignedBlocks (tape : ℕ → A) (m J : ℕ) : List (Fin m → A) :=
  List.ofFn fun i : Fin J => fun j : Fin m => tape (m * i.val + j.val)

/-- Even on an arbitrary deterministic tape, the fixed finite-time engine's limsup of
mean extracted work per symbol is strictly below the log alphabet size. -/
theorem finiteTime_workRate_limsup_lt (hm : 0 < m) (hA : 1 < Fintype.card A)
    (a : A) {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r)
    (μ : ((r : Fin L) → S r) → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hμsum : ∑ u, μ u = 1)
    (tape : ℕ → A) :
    let stages := @finiteTimeStages A _ _ m ⟨a⟩ L S _ _ _ G τ hτ
    Filter.limsup (fun J : ℕ =>
      ((meanWork (stages.map Ratchet.toCycle) (alignedBlocks tape m J) (fun _ => a) μ /
        ((m : ℝ) * (J : ℝ)) : ℝ) : EReal)) Filter.atTop <
      (Real.log (Fintype.card A : ℝ) : EReal) := by
  dsimp only
  obtain ⟨ceiling, hceiling, h⟩ :=
    finiteTime_workRate_eventually_le hm hA a S G τ hτ μ hμ hμsum
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe hceiling)
  apply (Filter.limsup_le_iff (f := Filter.atTop)).2
  intro y hy
  obtain ⟨z, hz, hzy⟩ := EReal.exists_between_coe_real hy
  obtain ⟨N, hN⟩ := h (z - ceiling) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz))
  filter_upwards [Filter.eventually_ge_atTop N] with J hJ
  refine lt_of_le_of_lt (EReal.coe_le_coe ?_) hzy
  have hlen : (alignedBlocks tape m J).length = J := by simp [alignedBlocks]
  simpa only [hlen, show ceiling + (z - ceiling) = z by ring] using
    hN (alignedBlocks tape m J) (hlen.symm ▸ hJ)

end WorkRate


section Reset

open scoped Matrix.Norms.Operator

variable [Fintype X] [Nonempty X]

private def resetProb (energy : X → ℝ) (x : X) : ℝ :=
  Real.exp (-energy x) / ∑ y, Real.exp (-energy y)

private theorem resetProb_pos (energy : X → ℝ) (x : X) : 0 < resetProb energy x :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun y _ => Real.exp_pos (-energy y)) Finset.univ_nonempty)

private theorem resetProb_sum (energy : X → ℝ) : ∑ x, resetProb energy x = 1 := by
  unfold resetProb
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun y _ => Real.exp_pos (-energy y)) Finset.univ_nonempty).ne'

private def resetMatrix (energy : X → ℝ) : Matrix X X ℝ :=
  fun _ y => resetProb energy y

variable [DecidableEq X]

private def resetGenerator (energy : X → ℝ) : Generator X where
  energy := energy
  rates := resetMatrix energy - 1
  offDiagonal_nonneg x y hxy := by
    simpa [Matrix.sub_apply, Matrix.one_apply, hxy, resetMatrix] using
      (resetProb_pos energy y).le
  rowSum_zero x := by
    change (∑ y : X, (resetProb energy y - (1 : Matrix X X ℝ) x y)) = 0
    simp [Finset.sum_sub_distrib, resetProb_sum, Matrix.one_apply]
  balance x y := by
    by_cases h : x = y
    · subst y
      rfl
    · simp only [Matrix.sub_apply, Matrix.one_apply, ite_eq_right h, ite_eq_right (Ne.symm h),
        sub_zero, resetMatrix, resetProb]
      ring

omit [Nonempty X] in
private theorem exp_smul_idempotent_real (Q : Matrix X X ℝ) (hQ : IsIdempotentElem Q)
    (t : ℝ) : NormedSpace.exp (t • Q) = 1 + (Real.exp t - 1) • Q := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) t
  have hs' : Summable (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) * t ^ (k + 1)) := by
    simpa only [smul_eq_mul] using (summable_nat_add_iff 1).mpr hs
  have ht : (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * t ^ (k + 1)) = Real.exp t - 1 := by
    rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum ℝ) t, hs.tsum_eq_zero_add]
    simp [smul_eq_mul]
  ext x y
  have hseries := exp_hasSum_entry (t • Q) x y
  have hcoeff (k : ℕ) :
      (((k + 1).factorial : ℝ)⁻¹) * ((t • Q) ^ (k + 1)) x y =
        (((k + 1).factorial : ℝ)⁻¹ * t ^ (k + 1)) * Q x y := by
    rw [smul_pow, hQ.pow_succ_eq, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← hseries.tsum_eq, hseries.summable.tsum_eq_zero_add]
  simp_rw [hcoeff]
  rw [hs'.tsum_mul_right, ht]
  simp

private theorem resetKernel (energy : X → ℝ) (t : ℝ) :
    NormedSpace.exp (t • (resetGenerator energy).rates) =
      Real.exp (-t) • (1 : Matrix X X ℝ) + (1 - Real.exp (-t)) • resetMatrix energy := by
  let P := resetMatrix energy
  have hP : IsIdempotentElem P := by
    ext x y
    change (∑ z, resetProb energy z * resetProb energy y) = resetProb energy y
    rw [← Finset.sum_mul, resetProb_sum, one_mul]
  have hsmul : t • (resetGenerator energy).rates = (-t) • (1 - P) := by
    change t • (P - 1) = _
    module
  rw [hsmul, exp_smul_idempotent_real _ hP.one_sub]
  module

end Reset

section Capacity

universe u

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- A finite-time cascade with its joint initial memory law. -/
structure Engine (A : Type u) [Fintype A] [DecidableEq A] (m : ℕ) where
  stageCount : ℕ
  memory : Fin stageCount → Type u
  [memoryFintype : ∀ r, Fintype (memory r)]
  [memoryDecidableEq : ∀ r, DecidableEq (memory r)]
  [memoryNonempty : ∀ r, Nonempty (memory r)]
  generator : (r : Fin stageCount) → Generator ((Fin m → A) × memory r)
  time : Fin stageCount → ℝ
  time_nonneg : ∀ r, 0 ≤ time r
  initial : ((r : Fin stageCount) → memory r) → ℝ
  initial_nonneg : ∀ x, 0 ≤ initial x
  initial_sum : ∑ x, initial x = 1

attribute [instance] Engine.memoryFintype Engine.memoryDecidableEq Engine.memoryNonempty

/-- The class with block length m and product of memory sizes at most s. -/
def EngineClass (A : Type u) [Fintype A] [DecidableEq A] (m s : ℕ) :=
  {E : Engine A m // Fintype.card ((r : Fin E.stageCount) → E.memory r) ≤ s}

/-- Work in units of kT per input symbol on the first J whole blocks.
The initial block parameter is overwritten by the first load. -/
def Engine.workRate [Nonempty A] {m : ℕ} (E : Engine A m) (tape : ℕ → A) (J : ℕ) : ℝ :=
  meanWork ((finiteTimeStages E.memory E.generator E.time E.time_nonneg).map Ratchet.toCycle)
    (alignedBlocks tape m J) (fun _ => Classical.choice ‹Nonempty A›) E.initial /
    ((m : ℝ) * (J : ℝ))

/-- Definition 1 on aligned prefixes. The competitor may vary with J and the tape. -/
def classCapacity [Nonempty A] (tape : ℕ → A) (m s : ℕ) : EReal :=
  Filter.liminf (fun J : ℕ => ⨆ E : EngineClass A m s, (E.val.workRate tape J : EReal))
    Filter.atTop

/-- The outer supremum over positive block lengths and memory budgets. -/
def capacity [Nonempty A] (tape : ℕ → A) : EReal :=
  ⨆ (m : {n : ℕ // 0 < n}) (s : {n : ℕ // 0 < n}), classCapacity tape m s

private theorem classCapacity_le [Nonempty A] {m s : ℕ} (hm : 0 < m)
    (hA : 1 < Fintype.card A) (tape : ℕ → A) :
    classCapacity tape m s ≤ (Real.log (Fintype.card A : ℝ) : EReal) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  obtain ⟨z, hz, hzy⟩ := EReal.exists_between_coe_real hy
  let ε := z - Real.log (Fintype.card A : ℝ)
  have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (s : ℝ) / (ε * m))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : Fintype.card (Fin m → A) = Fintype.card A ^ m := by simp
  have hB : 1 < Fintype.card (Fin m → A) := by
    rw [hcard]
    exact one_lt_pow₀ hA hm.ne'
  apply (Filter.liminf_le_of_frequently_le' ?_).trans hzy.le
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with J hJ
  apply iSup_le
  intro E
  apply EReal.coe_le_coe
  have hJ' : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_succ N).trans_le hJ
  have hNJ : (N : ℝ) ≤ J := by exact_mod_cast (Nat.le_succ N).trans hJ
  have hs : Real.log (s : ℝ) ≤ ε * m * J :=
    by simpa only [mul_comm (ε * (m : ℝ))] using
      ((div_lt_iff₀ (mul_pos hε hm')).mp (hN.trans_le hNJ)).le
  let stages := finiteTimeStages E.val.memory E.val.generator E.val.time E.val.time_nonneg
  have hw := meanWork_le stages (alignedBlocks tape m J)
    (fun _ => Classical.choice ‹Nonempty A›) E.val.initial E.val.initial_nonneg E.val.initial_sum hB
  dsimp only at hw
  have hlog := Real.log_le_log (zero_lt_one.trans_le hw.1) hw.2.1.le
  have hlogB : Real.log (Fintype.card (Fin m → A) : ℝ) =
      m * Real.log (Fintype.card A : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow]
  rw [hlogB] at hlog
  have hmemo : Real.log (Fintype.card ((r : Fin E.val.stageCount) → E.val.memory r) : ℝ)
      ≤ Real.log s :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast E.property)
  unfold Engine.workRate
  apply (div_le_iff₀ (mul_pos hm' hJ')).2
  have hlen : (alignedBlocks tape m J).length = J := by simp [alignedBlocks]
  rw [hlen] at hw
  calc
    _ ≤ _ := hw.2.2
    _ ≤ Real.log s + J * (m * Real.log (Fintype.card A : ℝ)) :=
      add_le_add hmemo (mul_le_mul_of_nonneg_left hlog hJ'.le)
    _ ≤ _ := by dsimp [ε] at hs; nlinarith only [hs]

private theorem capacity_le [Nonempty A] (hA : 1 < Fintype.card A) (tape : ℕ → A) :
    capacity tape ≤ (Real.log (Fintype.card A : ℝ) : EReal) :=
  iSup_le fun m => iSup_le fun _ => classCapacity_le m.property hA tape

/-- The Section 9 existential for one finite alphabet. -/
def AttainsCapacity (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] : Prop :=
  ∃ (m : {n : ℕ // 0 < n}) (s : {n : ℕ // 0 < n}) (E : EngineClass A m s),
    ∀ tape : ℕ → A,
      Filter.liminf (fun J : ℕ => (E.val.workRate tape J : EReal)) Filter.atTop = capacity tape

private theorem not_attainsCapacity_of_constant [Nonempty A] (hA : 1 < Fintype.card A)
    (a : A) (hcap : (Real.log (Fintype.card A : ℝ) : EReal) ≤ capacity (fun _ => a)) :
    ¬ AttainsCapacity A := by
  rintro ⟨m, s, E, hE⟩
  have hgap := finiteTime_workRate_limsup_lt m.property hA (Classical.choice ‹Nonempty A›)
    E.val.memory E.val.generator E.val.time E.val.time_nonneg
    E.val.initial E.val.initial_nonneg E.val.initial_sum (fun _ => a)
  have hliminf := Filter.liminf_le_limsup (f := Filter.atTop)
    (u := fun J : ℕ => (E.val.workRate (fun _ => a) J : EReal))
  exact (hliminf.trans_lt hgap).not_ge ((hE (fun _ => a)).symm ▸ hcap)

open scoped Matrix.Norms.Operator

private def resetEnergy {X : Type*} [DecidableEq X] (b : X) (height : ℝ) (x : X) : ℝ :=
  if x = b then 0 else height

private theorem sum_excluding_point {X : Type*} [Fintype X] [DecidableEq X] (b : X)
    (x y : ℝ) : (∑ a : X, if a = b then x else y) = x + ((Fintype.card X : ℝ) - 1) * y := by
  have hcard : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨b⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  have hsum : (∑ a ∈ (Finset.univ : Finset X).erase b, (if a = b then x else y)) =
      ∑ _a ∈ (Finset.univ : Finset X).erase b, y := by
    exact Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ, Nat.cast_sub (Nat.one_le_of_lt hcard)]
  simp [add_comm]

private theorem resetProb_at_point {X : Type*} [Fintype X] [DecidableEq X] (b : X)
    (height : ℝ) :
    resetProb (resetEnergy b height) b =
      1 / (1 + ((Fintype.card X : ℝ) - 1) * Real.exp (-height)) := by
  unfold resetProb
  have h (x : X) : Real.exp (-resetEnergy b height x) =
      if x = b then 1 else Real.exp (-height) := by
    by_cases hx : x = b <;> simp [resetEnergy, hx]
  simp only [h, eq_self, ite_true, sum_excluding_point]

private def resetEngine [Nonempty A] (m : ℕ) (b : Fin m → A) (height t : ℝ) (ht : 0 ≤ t) :
    EngineClass A m 1 :=
  ⟨{ stageCount := 1
     memory := fun _ => PUnit.{u + 1}
     generator := fun _ => resetGenerator (resetEnergy (b, (PUnit.unit : PUnit.{u + 1})) height)
     time := fun _ => t
     time_nonneg := fun _ => ht
     initial := fun _ => 1
     initial_nonneg := fun _ => zero_le_one
     initial_sum := by simp }, by simp⟩

private theorem resetEngine_workRate [Nonempty A] {m J : ℕ} (hm : 0 < m) (hJ : 0 < J)
    (a : A) (height t : ℝ) (ht : 0 ≤ t) :
    let b : Fin m → A := fun _ => a
    let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
    let p := resetProb (resetEnergy x₀ height) x₀
    (resetEngine m b height t ht).val.workRate (fun _ => a) J =
      (1 - Real.exp (-t)) * (1 - p) * height / m := by
  dsimp only
  let b : Fin m → A := fun _ => a
  let energy : (Fin m → A) × PUnit.{u + 1} → ℝ := resetEnergy (b, (PUnit.unit : PUnit.{u + 1})) height
  let E := (resetEngine m b height t ht).val
  let stages := finiteTimeStages E.memory E.generator E.time E.time_nonneg
  let S : Fin 1 → Type u := fun _ => PUnit
  let mem : (r : Fin 1) → S r := fun _ => PUnit.unit
  let start : Fin m → A := fun _ => Classical.choice ‹Nonempty A›
  let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
  let split := (Equiv.prodCongr (Equiv.refl (Fin m → A))
    (Equiv.piSplitAt (0 : Fin 1) S)).trans
      (Equiv.prodAssoc (Fin m → A) (S 0) ((j : { j : Fin 1 // j ≠ 0 }) → S j)).symm
  let C := ((resetGenerator energy).ratchet t ht).lift split
  have hstages : stages.map Ratchet.toCycle = [C.toCycle] := rfl
  have halign : alignedBlocks (fun _ => a) m J = List.replicate J b := by
    simp [alignedBlocks, b, List.ofFn_const]
  change meanWork (stages.map Ratchet.toCycle) (alignedBlocks (fun _ => a) m J)
      (fun _ => Classical.choice ‹Nonempty A›) E.initial / ((m : ℝ) * J) = _
  rw [hstages, halign]
  change meanWork [C.toCycle] (List.replicate J b) start
    (fun _ : (r : Fin 1) → S r => 1) / ((m : ℝ) * J) = _
  rw [oneStage_meanWork C.toCycle b start mem _ (by simp [S]) J]
  have hsum : (∑ y, C.kernel (b, mem) y * C.toCycle.work (b, mem) y) =
      (1 - Real.exp (-t)) * (1 - resetProb energy x₀) * height := by
    let toLocal : (Fin m → A) × ((r : Fin 1) → S r) ≃ (Fin m → A) × PUnit.{u + 1} :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.ofUnique _ _)
    have hlocal (x : (Fin m → A) × ((r : Fin 1) → S r)) :
        (split x).1 = toLocal x :=
      Prod.ext rfl (Subsingleton.elim _ _)
    have hstart : toLocal (b, mem) = x₀ := rfl
    let f (y : (Fin m → A) × PUnit.{u + 1}) : ℝ :=
      if y = x₀ then 0 else (1 - Real.exp (-t)) * resetProb energy y * height
    have hpoint (y : (Fin m → A) × ((r : Fin 1) → S r)) :
        C.kernel (b, mem) y * C.toCycle.work (b, mem) y = f (toLocal y) := by
      have hkernel : C.kernel (b, mem) y =
          NormedSpace.exp (t • (resetGenerator energy).rates) x₀ (toLocal y) := by
        change (if (split (b, mem)).2 = (split y).2 then
          NormedSpace.exp (t • (resetGenerator energy).rates) (split (b, mem)).1 (split y).1
          else 0) = _
        rw [ite_eq_left (Subsingleton.elim (split (b, mem)).2 (split y).2),
          hlocal, hlocal, hstart]
      have hwork : C.toCycle.work (b, mem) y = energy (toLocal y) - energy x₀ := by
        change energy (split y).1 - energy (split (b, mem)).1 = _
        rw [hlocal, hlocal, hstart]
      rw [hkernel, hwork, resetKernel]
      have hzero : energy x₀ = 0 := by simp [energy, x₀, resetEnergy]
      by_cases hy : toLocal y = x₀
      · simp [f, hy]
      · have hheight : energy (toLocal y) = height := ite_eq_right hy
        simp [f, hy, hzero, hheight, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Ne.symm hy, resetMatrix]
    simp_rw [hpoint]
    rw [toLocal.sum_comp]
    have hf (y : (Fin m → A) × PUnit.{u + 1}) : f y =
        (1 - Real.exp (-t)) * (resetProb energy y -
          (if y = x₀ then resetProb energy x₀ else 0)) * height := by
      by_cases hy : y = x₀ <;> simp [f, hy]
    simp_rw [hf, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      resetProb_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change ((J : ℝ) * (∑ y, C.kernel (b, mem) y * C.toCycle.work (b, mem) y)) /
      ((m : ℝ) * J) = (1 - Real.exp (-t)) * (1 - resetProb energy x₀) * height / m
  rw [hsum]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp

private theorem classCapacity_ge_reset [Nonempty A] {m : ℕ} (hm : 0 < m) (a : A)
    (height t : ℝ) (ht : 0 ≤ t) :
    let b : Fin m → A := fun _ => a
    let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
    let p := resetProb (resetEnergy x₀ height) x₀
    (((1 - Real.exp (-t)) * (1 - p) * height / m : ℝ) : EReal) ≤
      classCapacity (fun _ => a) m 1 := by
  dsimp only
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [Filter.eventually_ge_atTop 1] with J hJ
  rw [← resetEngine_workRate hm hJ a height t ht]
  exact le_iSup (fun E : EngineClass A m 1 => (E.val.workRate (fun _ => a) J : EReal))
    (resetEngine m (fun _ => a) height t ht)

/-- A constant tape has capacity log alphabet size in units of kT per symbol. -/
theorem constant_capacity [Nonempty A] (hA : 1 < Fintype.card A) (a : A) :
    capacity (fun _ => a) = (Real.log (Fintype.card A : ℝ) : EReal) := by
  refine le_antisymm (capacity_le hA _) (le_of_not_gt fun h => ?_)
  obtain ⟨z, hz, hzlog⟩ := EReal.exists_between_coe_real h
  let q : ℝ := Fintype.card A
  have hq : 2 ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card A : ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card A from hA)
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  let c := (max z 0 + Real.log q) / 2
  have hz' : z < Real.log q := EReal.coe_lt_coe_iff.mp hzlog
  have hmax : max z 0 < Real.log q := max_lt hz' hlog
  have hcpos : 0 < c := by dsimp [c]; linarith [le_max_right z 0]
  have hclog : c < Real.log q := by dsimp [c]; linarith
  have hzc : z < c := by dsimp [c]; linarith [le_max_left z 0]
  let δ := min (1 / 2 : ℝ) ((c - z) / (4 * c))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hzc) (by positivity))
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have htight : δ * (4 * c) ≤ c - z :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hcoef : z < (1 - δ) * (1 - δ) * c := by
    nlinarith [mul_pos hδ hcpos, mul_nonneg (sq_nonneg δ) hcpos.le]
  let t := -Real.log δ
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hδ.le (by linarith))
  have hexp : Real.exp (-t) = δ := by simp [t, Real.exp_log hδ]
  obtain ⟨n, hn⟩ := exists_nat_gt ((Real.log q + t) / (Real.log q - c))
  let m := n + 1
  have hm : 0 < m := Nat.zero_lt_succ n
  let height := (m : ℝ) * c
  have hheight : 0 ≤ height := mul_nonneg (Nat.cast_nonneg _) hcpos.le
  have hscale : height + t ≤ (n : ℝ) * Real.log q := by
    have hn' := (div_lt_iff₀ (sub_pos.mpr hclog)).mp hn
    dsimp [height, m]
    push_cast
    nlinarith only [hn', hclog]
  let b : Fin m → A := fun _ => a
  let x₀ : (Fin m → A) × PUnit.{u + 1} := (b, PUnit.unit)
  let p := resetProb (resetEnergy x₀ height) x₀
  have hcount : q ^ n ≤ (Fintype.card ((Fin m → A) × PUnit.{u + 1}) : ℝ) - 1 := by
    have hpow : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hcard : (Fintype.card ((Fin m → A) × PUnit.{u + 1}) : ℝ) = q ^ m := by
      simp [q]
    rw [hcard]
    change q ^ n ≤ q ^ (n + 1) - 1
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ q - 2 by linarith)]
  have hden : Real.exp t ≤
      1 + ((Fintype.card ((Fin m → A) × PUnit.{u + 1}) : ℝ) - 1) * Real.exp (-height) := by
    have hh := Real.exp_le_exp.mpr hscale
    rw [Real.exp_add, Real.exp_nat_mul (Real.log q) n,
      Real.exp_log (show 0 < q by linarith)] at hh
    have hdiv : Real.exp t ≤ q ^ n / Real.exp height :=
      (le_div_iff₀ (Real.exp_pos height)).2 (by rwa [mul_comm])
    rw [div_eq_mul_inv, ← Real.exp_neg] at hdiv
    linarith [mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-height)).le]
  have hp : p ≤ δ := by
    dsimp [p]
    rw [resetProb_at_point, ← hexp, Real.exp_neg t, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hden
  have hrate := classCapacity_ge_reset hm a height t ht
  change (((1 - Real.exp (-t)) * (1 - p) * height / m : ℝ) : EReal) ≤
    classCapacity (fun _ => a) m 1 at hrate
  rw [hexp] at hrate
  have hcomp : (1 - δ) * (1 - δ) * c ≤ (1 - δ) * (1 - p) * height / m := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [show (1 - δ) * (1 - p) * height / m =
        (1 - δ) * (1 - p) * c by dsimp [height]; field_simp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) (by linarith)) hcpos.le
  have houter : classCapacity (fun _ => a) m 1 ≤ capacity (fun _ => a) :=
    le_iSup_of_le ⟨m, hm⟩ (le_iSup_of_le ⟨1, Nat.one_pos⟩ le_rfl)
  exact hz.not_ge ((EReal.coe_le_coe (hcoef.le.trans hcomp)).trans (hrate.trans houter))

/-- The Section 9 question across all finite alphabets of size at least two. -/
private def claimAtUniverse : Prop :=
  ∃ (A : Type u) (f : Fintype A) (d : DecidableEq A) (n : Nonempty A),
    @Fintype.card A f > 1 ∧ @AttainsCapacity A f d n

private theorem resultAtUniverse : ¬ claimAtUniverse.{u} := by
  rintro ⟨A, f, d, n, hA, hE⟩
  let a : A := Classical.choice n
  exact @not_attainsCapacity_of_constant A f d n hA a (@constant_capacity A f d n hA a).ge hE

/-- The closed Section 9 existential on finite alphabets. -/
def claim : Prop := claimAtUniverse.{0}

/-- No fixed finite-time engine attains capacity on every deterministic tape. -/
theorem result : ¬ claim := resultAtUniverse.{0}

end Capacity

/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.constant_capacity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_capacity
/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.result'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms result

/--
info: 'D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.finiteTime_workRate_limsup_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteTime_workRate_limsup_lt

end

end D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

end
