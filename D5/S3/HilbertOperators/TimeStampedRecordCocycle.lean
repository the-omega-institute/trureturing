/- GID: D5/S3/HilbertOperators/TimeStampedRecordCocycle
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/TimeStampedRecordCocycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact record balance and causal restart supply a strongly continuous nonautonomous record cocycle. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HilbertOperators.TimeStampedRecordCocycle

open scoped InnerProductSpace
open Filter Topology

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

public abbrev OrderedTimes := {p : ℝ × ℝ // p.1 ≤ p.2}

private theorem record_norm_le
    (V : ℝ → ℝ → H →L[ℂ] H) (R : ℝ → ℝ → H →L[ℂ] K)
    (balance : ∀ s t, s ≤ t → ∀ x, ‖V t s x‖ ^ 2 + ‖R t s x‖ ^ 2 = ‖x‖ ^ 2)
    {s t : ℝ} (hst : s ≤ t) (x : H) : ‖R t s x‖ ≤ ‖x‖ := by
  nlinarith [balance s t hst x, sq_nonneg ‖V t s x‖, norm_nonneg (R t s x), norm_nonneg x]

private noncomputable def enlargementBound (V : ℝ → ℝ → H →L[ℂ] H)
    (x : H) (S s t T : ℝ) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 - ‖V s S x‖ ^ 2) + ‖V s S x - x‖ +
    Real.sqrt (‖V t S x‖ ^ 2 - ‖V T S x‖ ^ 2)

private theorem enlargement_bound
    (V : ℝ → ℝ → H →L[ℂ] H) (R : ℝ → ℝ → H →L[ℂ] K)
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, V t r (V r s x) = V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x,
      R t s x = R r s x + R t r (V r s x))
    (balance : ∀ s t, s ≤ t → ∀ x, ‖V t s x‖ ^ 2 + ‖R t s x‖ ^ 2 = ‖x‖ ^ 2)
    {S s t T : ℝ} (hSs : S ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x : H) :
    dist (R T S x) (R t s x) ≤ enlargementBound V x S s t T := by
  have hs : ‖R s S x‖ = Real.sqrt (‖x‖ ^ 2 - ‖V s S x‖ ^ 2) := by
    rw [show ‖x‖ ^ 2 - ‖V s S x‖ ^ 2 = ‖R s S x‖ ^ 2 by linarith [balance S s hSs x],
      Real.sqrt_sq (norm_nonneg _)]
  have ht : ‖R T t (V t S x)‖ =
      Real.sqrt (‖V t S x‖ ^ 2 - ‖V T S x‖ ^ 2) := by
    have hb := balance t T htT (V t S x)
    rw [cocycle S t T (hSs.trans hst) htT x] at hb
    rw [show ‖V t S x‖ ^ 2 - ‖V T S x‖ ^ 2 = ‖R T t (V t S x)‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  rw [dist_eq_norm, enlargementBound, ← hs, ← ht]
  have hdecomp : R T S x - R t s x =
      (R s S x + R t s (V s S x - x)) + R T t (V t S x) := by
    rw [restart S t T (hSs.trans hst) htT x, restart S s t hSs hst x, map_sub]
    abel
  rw [hdecomp]
  calc
    _ ≤ ‖R s S x + R t s (V s S x - x)‖ + ‖R T t (V t S x)‖ := norm_add_le _ _
    _ ≤ (‖R s S x‖ + ‖R t s (V s S x - x)‖) + ‖R T t (V t S x)‖ :=
      by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr; exact record_norm_le V R balance hst _

private theorem continuous_eval (V : ℝ → ℝ → H →L[ℂ] H)
    (hV : ∀ x, Continuous (fun p : OrderedTimes => V p.val.2 p.val.1 x))
    (x : H) (a b : OrderedTimes → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hle : ∀ p, a p ≤ b p) : Continuous (fun p => V (b p) (a p) x) := by
  let F : OrderedTimes → OrderedTimes := fun p => ⟨(a p,b p), hle p⟩
  have hF : Continuous F := (ha.prodMk hb).subtype_mk _
  exact (hV x).comp hF

private theorem continuous_bound (V : ℝ → ℝ → H →L[ℂ] H)
    (hV : ∀ x, Continuous (fun p : OrderedTimes => V p.val.2 p.val.1 x))
    (x : H) (S s t T : OrderedTimes → ℝ)
    (hS : Continuous S) (hs : Continuous s) (ht : Continuous t) (hT : Continuous T)
    (hSs : ∀ p, S p ≤ s p) (hst : ∀ p, s p ≤ t p) (htT : ∀ p, t p ≤ T p) :
    Continuous (fun p => enlargementBound V x (S p) (s p) (t p) (T p)) := by
  have h1 := continuous_eval V hV x S s hS hs hSs
  have h2 := continuous_eval V hV x S t hS ht (fun p => (hSs p).trans (hst p))
  have h3 := continuous_eval V hV x S T hS hT (fun p => (hSs p).trans ((hst p).trans (htT p)))
  exact ((Real.continuous_sqrt.comp (continuous_const.sub (h1.norm.pow 2))).add
    ((h1.sub continuous_const).norm)).add
    (Real.continuous_sqrt.comp ((h2.norm.pow 2).sub (h3.norm.pow 2)))

private theorem record_continuity
    (V : ℝ → ℝ → H →L[ℂ] H) (R : ℝ → ℝ → H →L[ℂ] K)
    (diagonal : ∀ t x, V t t x = x)
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, V t r (V r s x) = V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x,
      R t s x = R r s x + R t r (V r s x))
    (balance : ∀ s t, s ≤ t → ∀ x, ‖V t s x‖ ^ 2 + ‖R t s x‖ ^ 2 = ‖x‖ ^ 2)
    (hV : ∀ x, Continuous (fun p : OrderedTimes => V p.val.2 p.val.1 x))
    (x : H) : Continuous (fun p : OrderedTimes => R p.val.2 p.val.1 x) := by
  apply continuous_iff_continuousAt.mpr
  intro p0
  apply tendsto_iff_dist_tendsto_zero.mpr
  let s : OrderedTimes → ℝ := fun p => p.val.1
  let t : OrderedTimes → ℝ := fun p => p.val.2
  let S : OrderedTimes → ℝ := fun p => min (s p) (s p0)
  let T : OrderedTimes → ℝ := fun p => max (t p) (t p0)
  have hs : Continuous s := continuous_fst.comp continuous_subtype_val
  have ht : Continuous t := continuous_snd.comp continuous_subtype_val
  have hS : Continuous S := hs.min continuous_const
  have hT : Continuous T := ht.max continuous_const
  let B1 : OrderedTimes → ℝ := fun p => enlargementBound V x (S p) (s p) (t p) (T p)
  let B2 : OrderedTimes → ℝ := fun p => enlargementBound V x (S p) (s p0) (t p0) (T p)
  have h1 : Continuous B1 :=
    continuous_bound V hV x S s t T hS hs ht hT
      (fun _ => min_le_left ..) (fun p => p.property) (fun _ => le_max_left ..)
  have h2 : Continuous B2 :=
    continuous_bound V hV x S (fun _ => s p0) (fun _ => t p0) T
      hS continuous_const continuous_const hT
      (fun _ => min_le_right ..) (fun _ => p0.property) (fun _ => le_max_right ..)
  have hzero : B1 p0 + B2 p0 = 0 := by
    simp [B1, B2, enlargementBound, S, T, diagonal]
  apply squeeze_zero (fun p => dist_nonneg) ?_ (show Tendsto (fun p => B1 p + B2 p) (𝓝 p0) (𝓝 0) by
    rw [← hzero]
    exact (h1.add h2).continuousAt.tendsto)
  intro p
  calc
    _ ≤ dist (R (t p) (s p) x) (R (T p) (S p) x) +
        dist (R (T p) (S p) x) (R (t p0) (s p0) x) := dist_triangle _ _ _
    _ ≤ B1 p + B2 p := by
      apply add_le_add
      · rw [dist_comm]
        exact enlargement_bound V R cocycle restart balance (min_le_left ..)
          p.property (le_max_left ..) x
      · exact enlargement_bound V R cocycle restart balance (min_le_right ..)
          p0.property (le_max_right ..) x


/-- The record extension on the fixed Hilbert sum. Existing records are retained
only on the past subspace. -/
private noncomputable def recordStep (P : ℝ → K →L[ℂ] K) (V : ℝ → ℝ → H →L[ℂ] H)
    (R : ℝ → ℝ → H →L[ℂ] K) (t s : ℝ) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  E.symm.toContinuousLinearMap.comp
    ((((V t s).comp (ContinuousLinearMap.fst ℂ H K)).prod
      ((P s).comp (ContinuousLinearMap.snd ℂ H K) +
        (R t s).comp (ContinuousLinearMap.fst ℂ H K))).comp E.toContinuousLinearMap)

private theorem recordStep_apply (P : ℝ → K →L[ℂ] K) (V : ℝ → ℝ → H →L[ℂ] H)
    (R : ℝ → ℝ → H →L[ℂ] K) (t s : ℝ) (z : WithLp 2 (H × K)) :
    recordStep P V R t s z =
      WithLp.toLp 2 (V t s z.fst, P s z.snd + R t s z.fst) := rfl

/-- A continuous record extension of a forward cocycle, with its fixed-time
initial and final past subspaces. The record map need only be continuous
linear in the source vector: joint strong continuity follows from restart,
conservation of squared norm and continuity of the forward cocycle. -/
private theorem continuous_record_cocycle_aux
    (P : ℝ → K →L[ℂ] K) (V : ℝ → ℝ → H →L[ℂ] H)
    (R : ℝ → ℝ → H →L[ℂ] K)
    (diagonal : ∀ t x, V t t x = x)
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, V t r (V r s x) = V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x,
      R t s x = R r s x + R t r (V r s x))
    (balance : ∀ s t, s ≤ t → ∀ x, ‖V t s x‖ ^ 2 + ‖R t s x‖ ^ 2 = ‖x‖ ^ 2)
    (nest : ∀ s t, s ≤ t → ∀ f, P t (P s f) = P s f)
    (symmetric : ∀ t f g, ⟪P t f, g⟫_ℂ = ⟪f, P t g⟫_ℂ)
    (support : ∀ s t, s ≤ t → ∀ x, P t (R t s x) = R t s x ∧ P s (R t s x) = 0)
    (hP : ∀ f, Continuous (fun t => P t f))
    (hV : ∀ x, Continuous (fun p : OrderedTimes => V p.val.2 p.val.1 x)) :
    (∀ s t, s ≤ t → ∀ z : WithLp 2 (H × K),
      ‖recordStep P V R t s z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖P s z.snd‖ ^ 2) ∧
    (∀ s t, s ≤ t → ∀ z : WithLp 2 (H × K),
      P t (recordStep P V R t s z).snd = (recordStep P V R t s z).snd) ∧
    (∀ t (z : WithLp 2 (H × K)),
      recordStep P V R t t z = WithLp.toLp 2 (z.fst, P t z.snd)) ∧
    (∀ s r t, s ≤ r → r ≤ t → ∀ z : WithLp 2 (H × K),
      recordStep P V R t r (recordStep P V R r s z) = recordStep P V R t s z) ∧
    (∀ z : WithLp 2 (H × K),
      Continuous (fun p : OrderedTimes => recordStep P V R p.val.2 p.val.1 z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst z
    have horth : ⟪P s z.snd, R t s z.fst⟫_ℂ = 0 := by
      rw [symmetric, (support s t hst z.fst).2, inner_zero_right]
    rw [recordStep_apply, WithLp.prod_norm_sq_eq_of_L2]
    change ‖V t s z.fst‖ ^ 2 + ‖P s z.snd + R t s z.fst‖ ^ 2 = _
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← pow_two] at h
    linarith [balance s t hst z.fst]
  · intro s t hst z
    rw [recordStep_apply]
    change P t (P s z.snd + R t s z.fst) = _
    rw [map_add, nest s t hst, (support s t hst z.fst).1]
    rfl
  · intro t z
    have hzero : R t t z.fst = 0 := by
      have h := balance t t (le_refl t) z.fst
      rw [diagonal] at h
      apply norm_eq_zero.mp
      nlinarith
    rw [recordStep_apply, diagonal, hzero, add_zero]
  · intro s r t hsr hrt z
    rw [recordStep_apply, recordStep_apply, recordStep_apply]
    apply WithLp.ofLp_injective 2
    change (V t r (V r s z.fst), P r (P s z.snd + R r s z.fst) +
      R t r (V r s z.fst)) = (V t s z.fst, P s z.snd + R t s z.fst)
    rw [cocycle s r t hsr hrt, map_add, nest s r hsr,
      (support s r hsr z.fst).1, restart s r t hsr hrt, add_assoc]
  · intro z
    simp only [recordStep_apply]
    apply (WithLp.prod_continuous_toLp 2 H K).comp
    exact (hV z.fst).prodMk
      (((hP z.snd).comp (continuous_fst.comp continuous_subtype_val)).add
        (record_continuity V R diagonal cocycle restart balance hV z.fst))


universe u

/-- Linear forward and record maps on two complex Hilbert spaces. -/
public structure Problem where
  H : Type u
  K : Type u
  [addH : NormedAddCommGroup H]
  [addK : NormedAddCommGroup K]
  [innerH : InnerProductSpace ℂ H]
  [innerK : InnerProductSpace ℂ K]
  P : ℝ → K →L[ℂ] K
  V : ℝ → ℝ → H →L[ℂ] H
  R : ℝ → ℝ → H →L[ℂ] K

attribute [instance] Problem.addH Problem.addK Problem.innerH Problem.innerK

/-- Apply the record step at source, target and initial composite state. -/
@[expose] public noncomputable def readout (p : Problem.{u}) (q : ℝ × ℝ × WithLp 2 (p.H × p.K)) :
    WithLp 2 (p.H × p.K) :=
  WithLp.toLp 2 (p.V q.2.1 q.1 q.2.2.fst, p.P q.1 q.2.2.snd + p.R q.2.1 q.1 q.2.2.fst)

/-- The continuous time-stamped record extension. The past projections are
nested and orthogonal. The record has its own support, restart and norm
balance, with joint time continuity deduced from these hypotheses. -/
public theorem continuous_record_cocycle :
    ∀ p : Problem.{u},
      let observe : (ℝ × ℝ × WithLp 2 (p.H × p.K)) → WithLp 2 (p.H × p.K) := readout p
      (∀ t x, p.V t t x = x) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x,
        p.R t s x = p.R r s x + p.R t r (p.V r s x)) →
      (∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖ ^ 2 + ‖p.R t s x‖ ^ 2 = ‖x‖ ^ 2) →
      (∀ s t, s ≤ t → ∀ f, p.P t (p.P s f) = p.P s f) →
      (∀ t f g, ⟪p.P t f, g⟫_ℂ = ⟪f, p.P t g⟫_ℂ) →
      (∀ s t, s ≤ t → ∀ x, p.P t (p.R t s x) = p.R t s x ∧ p.P s (p.R t s x) = 0) →
      (∀ f, Continuous (fun t => p.P t f)) →
      (∀ x, Continuous (fun q : OrderedTimes => p.V q.val.2 q.val.1 x)) →
      (∀ s t, s ≤ t → ∀ z : WithLp 2 (p.H × p.K),
        ‖observe (s,t,z)‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖p.P s z.snd‖ ^ 2) ∧
      (∀ s t, s ≤ t → ∀ z : WithLp 2 (p.H × p.K),
        p.P t (observe (s,t,z)).snd = (observe (s,t,z)).snd) ∧
      (∀ t (z : WithLp 2 (p.H × p.K)),
        observe (t,t,z) = WithLp.toLp 2 (z.fst, p.P t z.snd)) ∧
      (∀ s r t, s ≤ r → r ≤ t → ∀ z : WithLp 2 (p.H × p.K),
        observe (r,t,observe (s,r,z)) = observe (s,t,z)) ∧
      (∀ z : WithLp 2 (p.H × p.K),
        Continuous (fun q : OrderedTimes => observe (q.val.1,q.val.2,z))) := by
  intro p observe hdiag hc hr hb hn hs hsupport hp hv
  dsimp only [observe, readout]
  simpa only [recordStep_apply] using
    continuous_record_cocycle_aux p.P p.V p.R hdiag hc hr hb hn hs hsupport hp hv

end D5.S3.HilbertOperators.TimeStampedRecordCocycle
