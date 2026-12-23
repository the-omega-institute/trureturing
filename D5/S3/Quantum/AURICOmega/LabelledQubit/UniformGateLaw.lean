/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform native address stream induces the co-moving row law and its critical Bloch limits. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount
import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius

/-! # Uniform native gate law

An address stream is sampled from the infinite product of the uniform law
on the 64 native addresses. A row prefix splits into disjoint events
indexed by the first address. Independence gives the native prefix
recursion, and equality on cylinders gives the law of the infinite path.
-/

namespace D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw

open NativeFrameLaw
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section

abbrev GateStream := ℕ → Fin 64

def uniformAddress : Measure (Fin 64) := (64 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure uniformAddress := by
  constructor
  norm_num [uniformAddress, ← Finset.coe_univ, Measure.count_apply_finset]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def gateLaw : Measure GateStream := Measure.infinitePi fun _ : ℕ => uniformAddress

instance : IsProbabilityMeasure gateLaw := by
  unfold gateLaw
  infer_instance

private theorem measurable_tail : Measurable (fun gates : GateStream => fun k : ℕ => gates (k + 1)) :=
  Measurable.of_eval fun k => measurable_pi_apply (k + 1)

private theorem gateLaw_head : gateLaw.map (fun gates => gates 0) = uniformAddress :=
  Measure.infinitePi_map_eval _ 0

private theorem gateLaw_tail : gateLaw.map (fun gates => fun k : ℕ => gates (k + 1)) = gateLaw :=
  Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective

private theorem indep_head_tail :
    IndepFun (fun gates : GateStream => gates 0) (fun (gates : GateStream) (k : ℕ) => gates (k + 1)) gateLaw := by
  let S : Set ℕ := {0}
  let T : Set ℕ := Set.range Nat.succ
  have hd : Disjoint S T := by simp [S, T, Set.disjoint_singleton_left]
  have hi : iIndepFun (fun k (gates : GateStream) => gates k) gateLaw :=
    iIndepFun_infinitePi (X := fun _ (g : Fin 64) => g) (fun _ => measurable_id)
  exact (hi.indepFun_set S T hd (fun k => measurable_pi_apply k)).comp
    (measurable_pi_apply (⟨0, rfl⟩ : S))
    (Measurable.of_eval fun k => measurable_pi_apply (⟨k + 1, k, rfl⟩ : T))

private theorem gateLaw_head_tail (g : Fin 64) {A : Set GateStream} (hA : MeasurableSet A) :
    gateLaw.real ({gates | gates 0 = g} ∩ {gates | (fun k : ℕ => gates (k + 1)) ∈ A}) =
      gateLaw.real A / 64 := by
  change gateLaw.real ((fun gates : GateStream => gates 0) ⁻¹' {g} ∩
    (fun gates : GateStream => fun k : ℕ => gates (k + 1)) ⁻¹' A) = _
  rw [Measure.real, indep_head_tail.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton g) hA,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton g),
    ← Measure.map_apply measurable_tail hA, gateLaw_head, gateLaw_tail]
  simp [uniformAddress, Measure.real, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

/-- The row at time `n` is the preimage of the axis after the first `n + 1`
actual beats, transported through the prescribed prior inverse frame. -/
def coMovingRows (prior : Equiv.Perm Row) (gates : GateStream) (n : ℕ) : Row :=
  prior ((productPerm (List.ofFn (fun k : Fin (n + 1) => gates k))).symm 0)

private theorem coMovingRows_zero (prior : Equiv.Perm Row) (gates : GateStream) :
    coMovingRows prior gates 0 = prior ((beatPerm (gates 0)).symm 0) := by
  simp only [coMovingRows, List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem coMovingRows_shift (prior : Equiv.Perm Row) (gates : GateStream) (n : ℕ) :
    coMovingRows prior gates (n + 1) =
      coMovingRows ((beatPerm (gates 0)).symm.trans prior) (fun k => gates (k + 1)) n := by
  unfold coMovingRows
  rw [List.ofFn_succ]
  rfl

private theorem measurable_coMovingRows (prior : Equiv.Perm Row) :
    Measurable (coMovingRows prior) := by
  apply Measurable.of_eval
  intro n
  have observed := (Measurable.of_discrete (f := fun p : Fin (n + 1) → Fin 64 =>
      wordRow prior p (Fin.last n))).comp
    (Measurable.of_eval fun (k : Fin (n + 1)) => measurable_pi_apply (X := fun _ : ℕ => Fin 64) (k : ℕ))
  convert observed using 1
  funext gates
  exact (wordRow_restrict prior gates (Fin.last n)).symm

private def rowCylinder (word : ℕ → Row) (n : ℕ) : Set (ℕ → Row) :=
  {rows | ∀ k : Fin n, rows k = word k}

private theorem measurable_rowCylinder (word : ℕ → Row) (n : ℕ) :
    MeasurableSet (rowCylinder word n) := by
  have he : rowCylinder word n = ⋂ k : Fin n, (fun rows : ℕ → Row => rows k) ⁻¹' {word k} := by
    ext rows
    simp [rowCylinder]
  rw [he]
  exact MeasurableSet.iInter fun k => measurable_pi_apply (k : ℕ) (measurableSet_singleton _)

/-- The probability of a row word under the actual address stream is the
recursive native prefix mass. -/
theorem gateLaw_prefix (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    gateLaw.real {gates | ∀ k : Fin n, coMovingRows prior gates k = word k} =
      prefixMass prior word n := by
  classical
  induction n generalizing prior word with
  | zero => simp [prefixMass]
  | succ n ih =>
    let fibre := Finset.univ.filter (fun g : Fin 64 => prior ((beatPerm g).symm 0) = word 0)
    let A (g : Fin 64) :=
      coMovingRows ((beatPerm g).symm.trans prior) ⁻¹'
        rowCylinder (fun k => word (k + 1)) n
    have hA (g : Fin 64) : MeasurableSet (A g) :=
      measurable_coMovingRows _ (measurable_rowCylinder _ _)
    let E (g : Fin 64) := {gates : GateStream | gates 0 = g} ∩
      {gates | (fun k : ℕ => gates (k + 1)) ∈ A g}
    have hword :
        {gates | ∀ k : Fin (n + 1), coMovingRows prior gates k = word k} =
          ⋃ g ∈ fibre, E g := by
      ext gates
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fibre, Finset.mem_filter, Finset.mem_univ,
        true_and, E, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨gates 0, ?_, rfl, ?_⟩
        · simpa only [Fin.val_zero, coMovingRows_zero] using h 0
        · intro k
          simpa only [Fin.val_succ, coMovingRows_shift] using h k.succ
      · rintro ⟨g, hg, rflGate, ht⟩
        intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa only [Fin.val_zero, coMovingRows_zero, rflGate] using hg
        · simpa only [Fin.val_succ, coMovingRows_shift, rflGate] using ht k
    have hd : Set.PairwiseDisjoint (↑fibre) E := by
      intro g _ h _ hne
      refine Set.disjoint_left.mpr fun gates hg hh => hne ?_
      exact hg.1.symm.trans hh.1
    have hm (g : Fin 64) : MeasurableSet (E g) :=
      (measurable_pi_apply (X := fun _ : ℕ => Fin 64) 0
        (t := {g}) (measurableSet_singleton g)).inter (measurable_tail (hA g))
    rw [hword, measureReal_biUnion_finset hd (fun g _ => hm g), prefixMass, Finset.sum_div]
    exact Finset.sum_congr rfl fun g _ => by
      rw [gateLaw_head_tail g (hA g)]
      exact congrArg (· / 64) (ih ((beatPerm g).symm.trans prior) (fun k => word (k + 1)))

private def rowPrefix (n : ℕ) (rows : ℕ → Row) (k : Fin n) : Row := rows k

private theorem measurable_rowPrefix (n : ℕ) : Measurable (rowPrefix n) :=
  Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)

/-- The entire row path obtained from independent uniform native addresses
has the acting-row measure for the row of the prescribed prior inverse. -/
theorem coMovingRows_map_eq_rowLaw (prior : Equiv.Perm Row) :
    gateLaw.map (coMovingRows prior) = rowLaw (prior 0) := by
  let μ := gateLaw.map (coMovingRows prior)
  let ν := rowLaw (prior 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_coMovingRows prior).aemeasurable).2
      inferInstance
  have hprefix (n : ℕ) : μ.map (rowPrefix n) = ν.map (rowPrefix n) := by
    apply Measure.ext_of_singleton
    intro p
    let word (k : ℕ) : Row := if h : k < n then p ⟨k, h⟩ else 0
    have hp : rowPrefix n ⁻¹' {p} = rowCylinder word n := by
      ext rows
      simp [rowPrefix, rowCylinder, word, funext_iff]
    simp only [Measure.map_apply (measurable_rowPrefix n) (measurableSet_singleton p), hp]
    have hr : μ.real (rowCylinder word n) = ν.real (rowCylinder word n) := by
      unfold μ Measure.real
      rw [Measure.map_apply (measurable_coMovingRows prior) (measurable_rowCylinder word n)]
      change gateLaw.real {gates | ∀ k : Fin n, coMovingRows prior gates k = word k} = _
      exact (gateLaw_prefix prior word n).trans (prefixMass_eq_rowLaw prior word n)
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal hr
  apply ext_of_generate_finite (measurableCylinders fun _ : ℕ => Row)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders _ (by simp)
  intro s hs
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
  let n := I.sup id + 1
  let restrict (p : Fin n → Row) (i : I) : Row :=
    p ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have he : cylinder I A = rowPrefix n ⁻¹' (restrict ⁻¹' A) := rfl
  have hm := Measurable.of_discrete (f := restrict) hA
  rw [he, ← Measure.map_apply (measurable_rowPrefix n) hm,
    ← Measure.map_apply (measurable_rowPrefix n) hm, hprefix]

/-- Under independent uniform native addresses, the critical signed Bloch
trajectory of every fixed nonzero preparation in the Bloch ball has the
critical radius and purity limits. -/
theorem critical_bloch_radius_and_purity_ae (prior : Equiv.Perm Row) (v : Row → ℝ)
    (hv : v ≠ 0) (hball : radiusSq (populations v) ≤ 1) :
    ∀ᵐ gates ∂gateLaw,
      let R := fun n => blochRadius (blochOrbit (coMovingRows prior gates) v n)
      let P := fun n => purity (populations (blochOrbit (coMovingRows prior gates) v n))
      limsup R atTop = 1 ∧ liminf R atTop = 0 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, R k ^ 2) / n) atTop (𝓝 0) ∧
      limsup P atTop = 1 / 2 ∧ liminf P atTop = 1 / 4 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, P k) / n) atTop (𝓝 (1 / 4)) := by
  have h := critical_bloch_radius_and_purity (prior 0) v hv hball
  rw [← coMovingRows_map_eq_rowLaw prior] at h
  exact ae_of_ae_map (measurable_coMovingRows prior).aemeasurable h

end

end D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
