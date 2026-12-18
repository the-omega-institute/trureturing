/- GID: D5/S3/Geometry/FrankTiles/PathMeasure
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/PathMeasure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite transition kernels and exponentially controlled probabilities on signed paths. -/

import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import D5.S3.Geometry.FrankTiles.SignedPaths

/-! Finite transition kernels and exponentially controlled probabilities on signed paths. -/

section

open scoped ENNReal
open Finset Set MeasureTheory ProbabilityTheory Preorder

namespace FrankFiniteTrajectory

noncomputable section

variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

private abbrev History (L : Type*) (n : ℕ) := Finset.Iic n → L

private def kernel (w : (n : ℕ) → History L n → L → ℝ≥0∞) (n : ℕ) :
    Kernel (History L n) L where
  toFun h := Measure.sum (fun a : L => w n h a • Measure.dirac a)
  measurable' := measurable_of_finite _

private theorem kernel_apply (w : (n : ℕ) → History L n → L → ℝ≥0∞) (n : ℕ)
    (h : History L n) (a : L) : kernel w n h {a} = w n h a := by
  classical
  rw [kernel, Kernel.coe_mk, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  rw [Finset.sum_eq_single a]
  · simp [Measure.dirac_apply']
  · intro b _ hba
    simp [Measure.dirac_apply', hba]
  · simp

private theorem isMarkovKernel (w : (n : ℕ) → History L n → L → ℝ≥0∞)
    (hw : ∀ n h, ∑ a, w n h a = 1) (n : ℕ) : IsMarkovKernel (kernel w n) := by
  constructor
  intro h
  constructor
  rw [kernel, Kernel.coe_mk, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simpa using hw n h

private def last {n : ℕ} (h : History L n) : L := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩

private def previous {n : ℕ} (h : History L (n + 1)) : History L n :=
  frestrictLe₂ (π := fun _ => L) n.le_succ h

omit [Fintype L] in
private theorem partialTraj_singleton_succ [Finite L] (κ : (n : ℕ) → Kernel (History L n) L)
    [∀ n, IsMarkovKernel (κ n)] (x : History L 0) (n : ℕ) (h : History L (n + 1)) :
    Kernel.partialTraj (X := fun _ => L) κ 0 (n + 1) x {h} =
      κ n (previous h) {last h} * Kernel.partialTraj (X := fun _ => L) κ 0 n x {previous h} := by
  classical
  let _ := Fintype.ofFinite L
  rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
    Kernel.comp_apply' _ _ _ (measurableSet_singleton _), lintegral_fintype,
    Finset.sum_eq_single (previous h)]
  · congr 1
    rw [Kernel.partialTraj_succ_self, Kernel.map_apply' _ (by fun_prop) _
      (measurableSet_singleton _),
      Kernel.id_prod_apply' _ _ ((measurable_IicProdIoc (X := fun _ => L))
        (measurableSet_singleton h)), Kernel.map_apply' _ (by fun_prop)]
    · congr 1
      ext a
      change (_root_.IicProdIoc (X := fun _ => L) n (n + 1) (previous h,
        MeasurableEquiv.piSingleton (X := fun _ => L) n a) = h) ↔ a = last h
      constructor
      · intro he
        have hh := congrFun he ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
        simpa [_root_.IicProdIoc, MeasurableEquiv.piSingleton, last] using hh
      · intro he
        subst a
        funext i
        simp only [_root_.IicProdIoc]
        split_ifs with hi
        · rfl
        · have hi' : i.val = n + 1 := by have := Finset.mem_Iic.mp i.property; omega
          have : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hi'
          subst i
          simp [MeasurableEquiv.piSingleton, last]
    · exact (Set.toFinite _).measurableSet
  · intro y _ hy
    have hz : Kernel.partialTraj (X := fun _ => L) κ n (n + 1) y {h} = 0 := by
      rw [Kernel.partialTraj_succ_self, Kernel.map_apply' _ (by fun_prop) _
        (measurableSet_singleton _)]
      have hs : (_root_.IicProdIoc (X := fun _ => L) n (n + 1)) ⁻¹' {h} ⊆
          Prod.fst ⁻¹' {previous h} := by
        intro p hp
        change _root_.IicProdIoc (X := fun _ => L) n (n + 1) p = h at hp
        change p.1 = previous h
        rw [previous, ← hp]
        exact (congrFun (frestrictLe₂_comp_IicProdIoc (X := fun _ => L) n.le_succ) p).symm
      refine le_antisymm ((measure_mono hs).trans_eq ?_) bot_le
      rw [Kernel.id_prod_apply' _ _ (measurable_fst (measurableSet_singleton _))]
      have he : Prod.mk y ⁻¹' (Prod.fst ⁻¹' {previous h}) = (∅ : Set (Finset.Ioc n (n + 1) → L))
        := by
        ext z
        simp [hy]
      rw [he, measure_empty]
    rw [hz, zero_mul]
  · simp

end

end FrankFiniteTrajectory

end

section

set_option autoImplicit false
open scoped BigOperators ENNReal NNReal
open FrankAbsorption FrankFiniteTrajectory MeasureTheory ProbabilityTheory Preorder Set

namespace FrankContact

noncomputable section

private abbrev Label := Digit × Digit

private def startLabel : Label := (0, 0)

private def pairedWords (z : ℕ → Label) : DigitStream × DigitStream :=
  (fun i => (z (i + 1)).1, fun i => (z (i + 1)).2)

private theorem measurable_pairedWords : Measurable pairedWords :=
  (Measurable.of_eval fun i : ℕ => measurable_fst.comp (measurable_pi_apply (i + 1))).prodMk
    (Measurable.of_eval fun i : ℕ => measurable_snd.comp (measurable_pi_apply (i + 1)))

private def histPrefix {n : ℕ} (h : History Label n) : Prefix n :=
  (fun i => (h ⟨i.val + 1, Finset.mem_Iic.mpr (by omega)⟩).1,
    fun i => (h ⟨i.val + 1, Finset.mem_Iic.mpr (by omega)⟩).2)

private def histEnd (k : ℕ) (s : ℤ) {n : ℕ} (h : History Label n) : ℤ :=
  prefixEnd k s (histPrefix h)

private theorem histEnd_zero (k : ℕ) (s : ℤ) (h : History Label 0) :
    histEnd k s h = s := by
  simp [histEnd, prefixEnd, prefixValue, wordValue, ternaryValue]

private theorem histEnd_succ (k : ℕ) (s : ℤ) {n : ℕ} (h : History Label (n + 1)) :
    histEnd k s h = forwardDisplacement k (histEnd k s (previous h)) (last h).2 (last h).1 := by
  let z : ℕ → Label := fun i =>
    if hi : i ≤ n + 1 then h ⟨i, Finset.mem_Iic.mpr hi⟩ else startLabel
  have hnew : histPrefix h = streamPrefix (n + 1) (pairedWords z) := by
    apply Prod.ext <;> funext i
    all_goals simp [histPrefix, streamPrefix, pairedWords, z, Nat.le_of_lt_succ i.isLt]
  have hold : histPrefix (previous h) = streamPrefix n (pairedWords z) := by
    apply Prod.ext <;> funext i
    all_goals simp [histPrefix, streamPrefix, pairedWords, z, previous, frestrictLe₂_apply]
  have hlast : last h = z (n + 1) := by simp [z, last]
  rw [histEnd, histEnd, hnew, hold, hlast, prefixEnd_stream_succ]
  rfl

private def mass (k : ℕ) (W : ℤ → ℝ) (s : ℤ) (a : Label) : ℝ :=
  if 0 < W s then
    W (forwardDisplacement k s a.2 a.1) /
      ∑ b : Label, W (forwardDisplacement k s b.2 b.1)
  else if a = startLabel then 1 else 0

private theorem mass_nonneg (k : ℕ) {W : ℤ → ℝ} (hW : ∀ t, 0 ≤ W t) (s : ℤ) (a : Label) :
    0 ≤ mass k W s a := by
  unfold mass
  split_ifs
  · exact div_nonneg (hW _) (Finset.sum_nonneg fun _ _ => hW _)
  · exact zero_le_one
  · exact le_rfl

private theorem mass_sum (k : ℕ) {W : ℤ → ℝ} {r : ℝ} (hr : 0 < r)
    (hrow : ∀ t, r * W t ≤ ∑ b : Label, W (forwardDisplacement k t b.2 b.1)) (s : ℤ) :
    ∑ a : Label, mass k W s a = 1 := by
  by_cases hs : 0 < W s
  · simp only [mass, ite_eq_left hs, ← Finset.sum_div]
    exact div_self (((mul_pos hr hs).trans_le (hrow s)).ne')
  · simp [mass, hs]

private theorem mass_mul_bound (k : ℕ) {W : ℤ → ℝ} {r : ℝ} (hr : 0 < r)
    (hW : ∀ t, 0 ≤ W t)
    (hrow : ∀ t, r * W t ≤ ∑ b : Label, W (forwardDisplacement k t b.2 b.1))
    (s : ℤ) (a : Label) : mass k W s a * W s ≤ W (forwardDisplacement k s a.2 a.1) * r⁻¹ := by
  by_cases hs : 0 < W s
  · have hden := (mul_pos hr hs).trans_le (hrow s)
    rw [mass, ite_eq_left hs]
    calc
      _ ≤ (W (forwardDisplacement k s a.2 a.1) / (r * W s)) * W s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (hW _) (mul_pos hr hs) (hrow s)) hs.le
      _ = _ := by field_simp
  · rw [le_antisymm (le_of_not_gt hs) (hW s), mul_zero]
    exact mul_nonneg (hW _) (inv_nonneg.mpr hr.le)

private def historyMass (k : ℕ) (s : ℤ) (W : ℤ → ℝ) (n : ℕ)
    (h : History Label n) (a : Label) : ℝ≥0∞ :=
  ENNReal.ofReal (mass k W (histEnd k s h) a)

private theorem historyMass_sum (k : ℕ) (s : ℤ) {W : ℤ → ℝ} {r : ℝ}
    (hr : 0 < r) (hW : ∀ t, 0 ≤ W t)
    (hrow : ∀ t, r * W t ≤ ∑ b : Label, W (forwardDisplacement k t b.2 b.1))
    (n : ℕ) (h : History Label n) : ∑ a, historyMass k s W n h a = 1 := by
  simp only [historyMass, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => mass_nonneg k hW _ a),
    mass_sum k hr hrow, ENNReal.ofReal_one]

private theorem partialTraj_bound (k : ℕ) (s : ℤ) {W : ℤ → ℝ} {r : ℝ}
    (hr : 0 < r) (hW : ∀ t, 0 ≤ W t) (hs : 0 < W s)
    (hrow : ∀ t, r * W t ≤ ∑ b : Label, W (forwardDisplacement k t b.2 b.1))
    (n : ℕ) (h : History Label n) :
    Kernel.partialTraj (X := fun _ => Label) (kernel (historyMass k s W)) 0 n
      (fun _ => startLabel) {h} ≤
        (ENNReal.ofReal (W s))⁻¹ * (ENNReal.ofReal (W (histEnd k s h))) *
          (ENNReal.ofReal r)⁻¹ ^ n := by
  let (i : ℕ) : IsMarkovKernel (kernel (historyMass k s W) i) :=
    FrankFiniteTrajectory.isMarkovKernel _ (historyMass_sum k s hr hW hrow) i
  induction n with
  | zero =>
    rw [histEnd_zero, pow_zero, mul_one, ENNReal.inv_mul_cancel
      ((ENNReal.ofReal_pos.mpr hs).ne') ENNReal.ofReal_ne_top]
    exact prob_le_one
  | succ n ih =>
    rw [partialTraj_singleton_succ, kernel_apply, historyMass]
    refine (mul_le_mul_right (ih (previous h)) _).trans ?_
    have hstep := ENNReal.ofReal_le_ofReal
      (mass_mul_bound k hr hW hrow (histEnd k s (previous h)) (last h))
    rw [ENNReal.ofReal_mul (mass_nonneg k hW _ _), ENNReal.ofReal_mul (hW _),
      ENNReal.ofReal_inv_of_pos hr, ← histEnd_succ] at hstep
    rw [pow_succ]
    calc
      _ = ((ENNReal.ofReal (W s))⁻¹ * (ENNReal.ofReal r)⁻¹ ^ n) *
          (ENNReal.ofReal (mass k W (histEnd k s (previous h)) (last h)) *
            ENNReal.ofReal (W (histEnd k s (previous h)))) := by ac_rfl
      _ ≤ ((ENNReal.ofReal (W s))⁻¹ * (ENNReal.ofReal r)⁻¹ ^ n) *
            (ENNReal.ofReal (W (histEnd k s h)) * (ENNReal.ofReal r)⁻¹) :=
        mul_le_mul_right hstep _
      _ = _ := by ac_rfl

private theorem ae_of_zero_singletons {A B : Type*} [Finite B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure A) (f : A → B) (hf : Measurable f) (p : B → Prop)
    (h : ∀ b, ¬p b → (μ.map f) {b} = 0) : ∀ᵐ x ∂μ, p (f x) := by
  rw [ae_iff]
  rw [show {x | ¬p (f x)} = ⋃ b : {b // ¬p b}, f ⁻¹' ({b.val} : Set B) by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨b, hb, he⟩ => he.symm ▸ hb⟩]
  apply measure_iUnion_null
  intro b
  rw [← Measure.map_apply hf (measurableSet_singleton _)]
  exact h b b.property

private def histOfPrefix {n : ℕ} (p : Prefix n) : History Label n :=
  fun i => if hi : i.val = 0 then startLabel else
    let j : Fin n := ⟨i.val - 1, by have := Finset.mem_Iic.mp i.property; omega⟩
    (p.1 j, p.2 j)

private theorem histOfPrefix_stream (n : ℕ) (z : ℕ → Label) (hz : z 0 = startLabel) :
    histOfPrefix (streamPrefix n (pairedWords z)) =
      frestrictLe (π := fun _ => Label) n z := by
  funext i
  rw [histOfPrefix, frestrictLe_apply]
  split_ifs with hi
  · rw [hi, hz]
  · simp only [streamPrefix, pairedWords]
    rw [show i.val - 1 + 1 = i.val by omega]

set_option maxHeartbeats 550000 in
-- The trajectory law requires both the almost-sure support and the cylinder estimate.
/-- A finite labelled Markov law on the actual signed paths. Nonnegative weights
with a lower row inequality suffice, and a path stays in the positive support. -/
theorem exists_signedPath_probability_of_weight
    (k : ℕ) (s : ℤ) (states : Finset ℤ) (W : ℤ → ℝ) (r B : ℝ)
    (hr : 0 < r) (hW : ∀ t, 0 ≤ W t) (hs : 0 < W s)
    (hB : ∀ t, W t ≤ B) (hsupport : ∀ t, 0 < W t → t ∈ states)
    (hrow : ∀ t, r * W t ≤ ∑ b : Digit × Digit, W (forwardDisplacement k t b.2 b.1)) :
    ∃ μ : Measure (SignedPath k s states), IsProbabilityMeasure μ ∧
      ∀ n (p : Prefix n), μ (pathCylinder k s states p) ≤
        ENNReal.ofReal (B / W s) * (ENNReal.ofReal r)⁻¹ ^ n := by
  let κ := kernel (historyMass k s W)
  let hκ : ∀ i : ℕ, IsMarkovKernel (κ i) :=
    FrankFiniteTrajectory.isMarkovKernel _ (historyMass_sum k s hr hW hrow)
  let x : History Label 0 := fun _ => startLabel
  let ν : Measure (ℕ → Label) := Kernel.traj (X := fun _ => Label) κ 0 x
  have hmarg (n : ℕ) : ν.map (frestrictLe (π := fun _ => Label) n) =
      Kernel.partialTraj (X := fun _ => Label) κ 0 n x :=
    Kernel.traj_map_frestrictLe_apply (X := fun _ => Label) (κ := κ) 0 n x
  have hz : ∀ᵐ z ∂ν, z 0 = startLabel := by
    have h := ae_of_zero_singletons ν (frestrictLe (π := fun _ => Label) 0)
      (measurable_frestrictLe 0) (fun h => h = x) (fun h hh => by
        rw [hmarg, Kernel.partialTraj_self, Kernel.id_apply]
        simp [Measure.dirac_apply', Ne.symm hh])
    filter_upwards [h] with z hz
    exact congrFun hz ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have hpos : ∀ᵐ z ∂ν, ∀ n, 0 < W (prefixEnd k s (streamPrefix n (pairedWords z))) := by
    apply ae_all_iff.mpr
    intro n
    apply ae_of_zero_singletons ν (frestrictLe (π := fun _ => Label) n)
      (measurable_frestrictLe n) (fun h => 0 < W (histEnd k s h))
    intro h hh
    rw [hmarg]
    have hb := partialTraj_bound k s hr hW hs hrow n h
    rw [le_antisymm (le_of_not_gt hh) (hW _), ENNReal.ofReal_zero, mul_zero, zero_mul] at hb
    exact le_antisymm hb bot_le
  let G : Set (ℕ → Label) :=
    {z | z 0 = startLabel ∧ ∀ n, 0 < W (prefixEnd k s (streamPrefix n (pairedWords z)))}
  have hG : MeasurableSet G := by
    apply MeasurableSet.inter ((measurable_pi_apply 0) (measurableSet_singleton _))
    change MeasurableSet {z : ℕ → Label |
      ∀ n, 0 < W (prefixEnd k s (streamPrefix n (pairedWords z)))}
    rw [show {z : ℕ → Label | ∀ n, 0 < W (prefixEnd k s (streamPrefix n (pairedWords z)))} =
      ⋂ n, {z : ℕ → Label | 0 < W (prefixEnd k s (streamPrefix n (pairedWords z)))} by
        ext z
        simp]
    apply MeasurableSet.iInter
    intro n
    exact ((continuous_streamPrefix n).measurable.comp measurable_pairedWords)
      ((Set.toFinite _).measurableSet : MeasurableSet {p : Prefix n | 0 < W (prefixEnd k s p)})
  let νG : Measure G := Measure.comap Subtype.val ν
  let hprob : IsProbabilityMeasure νG := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe hG).comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    exact (mem_ae_iff_prob_eq_one hG).mp (hz.and hpos)
  let f : G → SignedPath k s states :=
    fun z => ⟨pairedWords z.val, fun n => hsupport _ (z.property.2 n)⟩
  have hf : Measurable f := (measurable_pairedWords.comp measurable_subtype_coe).subtype_mk
  refine ⟨νG.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hprob, fun n p => ?_⟩
  rw [Measure.map_apply hf (measurableSet_pathCylinder k s states p),
    (MeasurableEmbedding.subtype_coe hG).comap_apply]
  have hsub : Subtype.val '' (f ⁻¹' pathCylinder k s states p) ⊆
      (frestrictLe (π := fun _ => Label) n) ⁻¹' {histOfPrefix p} := by
    rintro z ⟨y, hy, rfl⟩
    change streamPrefix n (pairedWords y.val) = p at hy
    rw [← hy]
    exact (histOfPrefix_stream n y.val y.property.1).symm
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _), hmarg]
  refine (partialTraj_bound k s hr hW hs hrow n (histOfPrefix p)).trans ?_
  rw [ENNReal.ofReal_div_of_pos hs, div_eq_mul_inv, mul_comm (ENNReal.ofReal B)]
  exact mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB _)) _) _

end

end FrankContact

end
