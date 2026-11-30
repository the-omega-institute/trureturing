/- GID: D5/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp weak recording cost with three registers, shared-rate local baths and collective permutations. -/

import D5.S3.LinearAlgebra.RootSystem.ExceptionalEight
import D5.S3.Quantum.Information.RecordWriting.TwoRegister
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FunProp
import D5.S3.Quantum.Information.RecordWriting.ThreeRecordReflectionGeometry
import D5.S3.Quantum.Information.RecordWriting.ThreeRecordBathDisplacement

/-! Finite lower bound for three classical binary records with arbitrary
collective permutations interleaved with shared-rate local baths. -/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace

namespace D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost

open TwoRegister (Law sign)
open LocalBathWeakRecording
open LocalBathLogDisplacement
open EightPointReflection

open private Vec cubeEquiv balancedSign rmsInner rmsInner_apply rmsInner_eq_euclidean
  rmsInner_comm rmsInner_sign_self relabel relabel_apply relabel_rmsInner roots mem_roots_iff K
  relabel_mem_K coordinateSign coordinateSupport coordinateSupport_le matchingProjection
  rmsInner_matchingProjection damp damp_mem_K damp_rmsInner_le from
  D5.S3.Quantum.Information.RecordWriting.ThreeRecordReflectionGeometry

open private l2 mean center signed halfGap centeredLog reducedPairPart normalizedCurrent
  stepError bathProfile norm_centeredLog_sub_le norm_bath_stepError_le from
  D5.S3.Quantum.Information.RecordWriting.ThreeRecordBathDisplacement

open private split bathLength bathLength_nonneg abs_to_uniform_after_bath
  Protocol.cost_nonneg Protocol.length_sq add_sq_bound activity_nonneg massVector_norm_sq
  sign_products halfContrast margin_of_readout from
  D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording


noncomputable section

private abbrev State := Law (Point (Fin 3))

private theorem cube_card : Fintype.card (Point (Fin 3)) = 8 := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr cubeEquiv).symm

private theorem dimension_eight : dimension (Fin 3) = 8 := by
  norm_num [dimension, cube_card]

private theorem sqrt_eight_pos : 0 < Real.sqrt 8 := by positivity

private theorem sqrt_eight_sq : (Real.sqrt 8) ^ 2 = 8 :=
  Real.sq_sqrt (by norm_num)

private def rmsNorm (x : Vec) : ℝ := ‖l2 x‖ / Real.sqrt 8

private theorem rmsNorm_nonneg (x : Vec) : 0 ≤ rmsNorm x :=
  div_nonneg (norm_nonneg _) sqrt_eight_pos.le

private theorem rmsNorm_sq (x : Vec) : rmsNorm x ^ 2 = rmsInner x x := by
  rw [rmsNorm, div_pow, sqrt_eight_sq, EuclideanSpace.real_norm_sq_eq, rmsInner_apply]
  simp only [l2, PiLp.toLp_apply, pow_two]

private theorem rmsNorm_eq_of_inner_eq {x y : Vec} (h : rmsInner x x = rmsInner y y) :
    rmsNorm x = rmsNorm y :=
  (sq_eq_sq₀ (rmsNorm_nonneg x) (rmsNorm_nonneg y)).mp (by rwa [rmsNorm_sq, rmsNorm_sq])

private theorem rmsNorm_triangle (x y : Vec) : rmsNorm (x + y) ≤ rmsNorm x + rmsNorm y := by
  rw [rmsNorm, rmsNorm, rmsNorm, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (l2 x) (l2 y)) sqrt_eight_pos.le

private theorem rmsNorm_smul (a : ℝ) (x : Vec) : rmsNorm (a • x) = |a| * rmsNorm x := by
  change ‖a • l2 x‖ / Real.sqrt 8 = |a| * (‖l2 x‖ / Real.sqrt 8)
  rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]

private theorem abs_rmsInner_le (x y : Vec) : |rmsInner x y| ≤ rmsNorm x * rmsNorm y := by
  rw [rmsInner_eq_euclidean, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
    rmsNorm, rmsNorm, div_mul_div_comm, ← pow_two, sqrt_eight_sq]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm (l2 x) (l2 y)) (by norm_num)

private theorem l2_comp {α γ : Type} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (x : γ → ℝ) : ‖l2 (fun k => x (e k))‖ = ‖l2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, l2, PiLp.toLp_apply]
  exact e.sum_comp (fun k => x k ^ 2)

private theorem centeredLog_comp {α γ : Type} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (x : γ → ℝ) (k : α) :
    centeredLog (fun j => x (e j)) k = centeredLog x (e k) := by
  simp only [centeredLog, center, mean, e.sum_comp (fun j => Real.log (1 + x j)),
    Fintype.card_congr e]

private theorem relabel_adjoint (e : Equiv.Perm (Fin 8)) (z x : Vec) :
    rmsInner z (relabel e x) = rmsInner (relabel e.symm z) x := by
  have hz : relabel e (relabel e.symm z) = z := by
    funext j
    simp
  simpa only [hz] using relabel_rmsInner e (relabel e.symm z) x

private theorem rmsInner_damp (e : Equiv.Perm (Fin 8)) (s z x : Vec) (a : ℝ) :
    rmsInner z (damp e s a x) = rmsInner z x -
      a * ((rmsInner z x - rmsInner z (relabel e x)) / 2 -
        rmsInner s x * rmsInner z s) := by
  change rmsInner z (x - a • matchingProjection e s x) = _
  rw [map_sub, map_smul, smul_eq_mul, rmsInner_matchingProjection]

private theorem damp_adjoint (e : Equiv.Perm (Fin 8)) (he : e.symm = e)
    (s z x : Vec) (a : ℝ) :
    rmsInner (damp e s a z) x = rmsInner z (damp e s a x) := by
  rw [rmsInner_comm (damp e s a z) x, rmsInner_damp, rmsInner_damp,
    rmsInner_comm x z, relabel_adjoint e x z, he, rmsInner_comm (relabel e x) z,
    rmsInner_comm x s, rmsInner_comm s z]
  ring

-- These tests control both the shared-sign injections and the RMS errors.
private def Probe (z : Vec) : Prop :=
  (∀ x ∈ K, |rmsInner z x| ≤ 3 / 2) ∧ rmsNorm z ≤ Real.sqrt 3

private theorem probe_relabel (e : Equiv.Perm (Fin 8)) {z : Vec} (hz : Probe z) :
    Probe (relabel e.symm z) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [← relabel_adjoint]
    exact hz.1 _ (relabel_mem_K e hx)
  · rw [rmsNorm_eq_of_inner_eq (relabel_rmsInner e.symm z z)]
    exact hz.2

private theorem probe_damp (e : Equiv.Perm (Fin 8)) (he : Function.Involutive e)
    (he' : e.symm = e) (P : Finset (Fin 8)) (hP : P.card = 4)
    (hodd : relabel e (balancedSign P) = -balancedSign P)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) {z : Vec} (hz : Probe z) :
    Probe (damp e (balancedSign P) r z) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [damp_adjoint e he']
    exact hz.1 _ (damp_mem_K e P hP hodd hr hr' hx)
  · apply le_trans _ hz.2
    apply (sq_le_sq₀ (rmsNorm_nonneg _) (rmsNorm_nonneg _)).mp
    rw [rmsNorm_sq, rmsNorm_sq]
    exact damp_rmsInner_le e he P hodd hr hr' z

private theorem probe_abs_le (z x : Vec) (hz : Probe z) :
    |rmsInner z x| ≤ (7 / 4 : ℝ) * rmsNorm x := by
  have h : Real.sqrt 3 ≤ (7 / 4 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact (abs_rmsInner_le z x).trans
    (mul_le_mul_of_nonneg_right (hz.2.trans h) (rmsNorm_nonneg x))

private def density (p : State) : Vec := fun j => 8 * p.mass (cubeEquiv j) - 1

private def logDensity (p : State) : Vec := centeredLog (density p)

private theorem density_sum (p : State) : (∑ j, density p j) = 0 := by
  simp only [density, Finset.sum_sub_distrib, ← Finset.mul_sum, cubeEquiv.sum_comp p.mass,
    p.normalized, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem density_uniform : density (uniform : State) = 0 := by
  funext j
  norm_num [density, uniform, dimension_eight]

private theorem logDensity_uniform : logDensity (uniform : State) = 0 := by
  funext j
  simp [logDensity, density_uniform, centeredLog, center, mean]

private theorem density_permute (e : Equiv.Perm (Point (Fin 3))) (p : State) :
    density (permute e p) = relabel (cubeEquiv.symm.permCongr e) (density p) := by
  funext j
  rw [relabel_apply]
  change 8 * p.mass (e.symm (cubeEquiv j)) - 1 =
    8 * p.mass (cubeEquiv (cubeEquiv.symm (e.symm (cubeEquiv j)))) - 1
  rw [Equiv.apply_symm_apply]

private theorem logDensity_permute (e : Equiv.Perm (Point (Fin 3))) (p : State) :
    logDensity (permute e p) = relabel (cubeEquiv.symm.permCongr e) (logDensity p) := by
  funext j
  rw [logDensity, density_permute]
  exact centeredLog_comp (cubeEquiv.symm.permCongr e).symm (density p) j

private def displacement (p q : State) : ℝ :=
  ‖massVector (fun x => q.mass x - p.mass x)‖

private theorem rmsNorm_density_sub (p q : State) :
    rmsNorm (density q - density p) = displacement p q := by
  unfold displacement
  apply (sq_eq_sq₀ (rmsNorm_nonneg _) (norm_nonneg _)).mp
  rw [rmsNorm_sq, rmsInner_apply, massVector_norm_sq, dimension_eight]
  have hpoint (j : Fin 8) :
      density q j - density p j = 8 * (q.mass (cubeEquiv j) - p.mass (cubeEquiv j)) := by
    unfold density
    ring
  simp only [Pi.sub_apply, ← pow_two, hpoint, mul_pow, ← Finset.mul_sum,
    cubeEquiv.sum_comp (fun x => (q.mass x - p.mass x) ^ 2)]
  ring

private theorem rmsNorm_density_step (p q : State) :
    rmsNorm (density q) ≤ rmsNorm (density p) + displacement p q := by
  have hd : density p + (density q - density p) = density q := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h := rmsNorm_triangle (density p) (density q - density p)
  rwa [hd, rmsNorm_density_sub] at h

private theorem density_tube (p : State) {l β : ℝ}
    (h : ∀ x, |p.mass x - (dimension (Fin 3))⁻¹| ≤ l) (hl : l ≤ β / 8) :
    ∀ j, |density p j| ≤ β := by
  intro j
  have he : density p j = 8 * (p.mass (cubeEquiv j) - (dimension (Fin 3))⁻¹) := by
    unfold density
    rw [dimension_eight]
    ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  linarith only [h (cubeEquiv j), hl]

private def pairLabel (i : Fin 3) : (Bool × Fiber i) ≃ Fin 8 :=
  (split i).symm.trans cubeEquiv.symm

private theorem fiber_card (i : Fin 3) : Fintype.card (Fiber i) = 4 := by
  have h : 8 = 2 * Fintype.card (Fiber i) := by
    simpa only [cube_card, Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr (split i)
  omega

private def pairFlip (i : Fin 3) : Equiv.Perm (Bool × Fiber i) where
  toFun k := (!k.1, k.2)
  invFun k := (!k.1, k.2)
  left_inv := by rintro ⟨b, y⟩; cases b <;> rfl
  right_inv := by rintro ⟨b, y⟩; cases b <;> rfl

private def matchingSwap (i : Fin 3) : Equiv.Perm (Fin 8) :=
  (pairLabel i).permCongr (pairFlip i)

private theorem matchingSwap_apply (i : Fin 3) (b : Bool) (y : Fiber i) :
    matchingSwap i (pairLabel i (b, y)) = pairLabel i (!b, y) := by
  simp only [matchingSwap, Equiv.permCongr_apply, Equiv.symm_apply_apply] <;> rfl

private theorem matchingSwap_involutive (i : Fin 3) : Function.Involutive (matchingSwap i) := by
  intro j
  obtain ⟨⟨b, y⟩, rfl⟩ := (pairLabel i).surjective j
  rw [matchingSwap_apply, matchingSwap_apply]
  cases b <;> rfl

private theorem matchingSwap_symm (i : Fin 3) : (matchingSwap i).symm = matchingSwap i := by
  apply Equiv.ext
  intro j
  apply (matchingSwap i).injective
  rw [Equiv.apply_symm_apply, matchingSwap_involutive i j]

private def positiveEndpoints (i : Fin 3) : Finset (Fin 8) :=
  Finset.univ.map
    ⟨fun y => pairLabel i (true, y), fun _ _ h => congrArg Prod.snd ((pairLabel i).injective h)⟩

private theorem positiveEndpoints_card (i : Fin 3) : (positiveEndpoints i).card = 4 := by
  simp only [positiveEndpoints, Finset.card_map, Finset.card_univ, fiber_card]

private theorem pair_sign (i : Fin 3) (b : Bool) (y : Fiber i) :
    balancedSign (positiveEndpoints i) (pairLabel i (b, y)) = if b then 1 else -1 := by
  have hmem : pairLabel i (b, y) ∈ positiveEndpoints i ↔ b = true := by
    unfold positiveEndpoints
    constructor
    · intro h
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
      exact (congrArg Prod.fst ((pairLabel i).injective hz)).symm
    · rintro rfl
      exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩
  simp only [balancedSign, hmem]

private theorem matchingSign_odd (i : Fin 3) :
    relabel (matchingSwap i) (balancedSign (positiveEndpoints i)) =
      -balancedSign (positiveEndpoints i) := by
  funext j
  obtain ⟨⟨b, y⟩, rfl⟩ := (pairLabel i).surjective j
  rw [relabel_apply, matchingSwap_symm, matchingSwap_apply, Pi.neg_apply, pair_sign, pair_sign]
  cases b <;> norm_num

private theorem matchingSign_mem (i : Fin 3) : balancedSign (positiveEndpoints i) ∈ K :=
  subset_convexHull ℝ roots
    ((mem_roots_iff _).mpr (Or.inl ⟨positiveEndpoints i, positiveEndpoints_card i, rfl⟩))

private theorem matchingSign_inner (i : Fin 3) (x : Vec) :
    rmsInner (balancedSign (positiveEndpoints i)) x =
      mean (halfGap (fun k => x (pairLabel i k))) := by
  have hgap :
      (∑ y : Fiber i, halfGap (fun k => x (pairLabel i k)) y) =
        ((∑ y : Fiber i, x (pairLabel i (true, y))) -
         (∑ y : Fiber i, x (pairLabel i (false, y)))) / 2 := by
    simp only [halfGap, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [rmsInner_apply, ← (pairLabel i).sum_comp
    (fun j => balancedSign (positiveEndpoints i) j * x j),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pair_sign, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
    Finset.sum_neg_distrib, mean, fiber_card, Nat.cast_ofNat, hgap]
  ring

private theorem matchingProjection_pair (i : Fin 3) (x : Vec) (b : Bool) (y : Fiber i) :
    matchingProjection (matchingSwap i) (balancedSign (positiveEndpoints i)) x
        (pairLabel i (b, y)) = reducedPairPart (fun k => x (pairLabel i k)) (b, y) := by
  change (1 / 2 : ℝ) * (x (pairLabel i (b, y)) -
      relabel (matchingSwap i) x (pairLabel i (b, y))) -
    rmsInner (balancedSign (positiveEndpoints i)) x *
        balancedSign (positiveEndpoints i) (pairLabel i (b, y)) = _
  rw [matchingSign_inner, pair_sign, relabel_apply, matchingSwap_symm, matchingSwap_apply]
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
    reducedPairPart, signed, center, halfGap] <;> ring

private theorem bathProfile_label (i : Fin 3) (p : State) :
    bathProfile i p = fun k => density p (pairLabel i k) := by
  funext k
  simp only [bathProfile, density, dimension_eight, pairLabel, Equiv.trans_apply,
    Equiv.apply_symm_apply, endpoint] <;> cases k <;> rfl

private theorem logDensity_pair (i : Fin 3) (p : State) (k : Bool × Fiber i) :
    centeredLog (bathProfile i p) k = logDensity p (pairLabel i k) := by
  rw [bathProfile_label]
  exact centeredLog_comp (pairLabel i) (density p) k

private theorem reciprocal_bounds {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ 1 / 2) :
    1 / (1 - β) ≤ 1 + 2 * β ∧ β / (1 - β) ≤ 2 * β ∧
      2 * (β / (1 - β)) + (β ^ 2 / (1 - β ^ 2)) / (1 - β) ≤ 6 * β := by
  have hp : 0 < 1 - β := by linarith
  have hsq : β ^ 2 ≤ β / 2 := by
    nlinarith only [mul_nonneg h₀ (show 0 ≤ 1 / 2 - β by linarith)]
  have hp' : 0 < 1 - β ^ 2 := by linarith
  have hlin : β / (1 - β) ≤ 2 * β := by
    apply (div_le_iff₀ hp).2
    nlinarith only [hsq]
  have hquad : β ^ 2 / (1 - β ^ 2) ≤ β := by
    calc
      _ ≤ (β / 2) / (1 - β ^ 2) := div_le_div_of_nonneg_right hsq hp'.le
      _ ≤ (β / 2) / (1 / 2) := div_le_div_of_nonneg_left (by linarith)
        (by norm_num) (by linarith)
      _ = _ := by ring
  have hquad' := (div_le_div_of_nonneg_right hquad hp.le).trans hlin
  refine ⟨(div_le_iff₀ hp).2 (by nlinarith only [hsq]), hlin, ?_⟩
  linarith only [hlin, hquad']

private theorem bath_log_step (i : Fin 3) (r : Rates) (p : State) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (hx : ∀ j, |density p j| ≤ β) (hx' : ∀ j, |density (r.apply i p) j| ≤ β) :
    ∃ v : ℝ, ∃ E : Vec,
      logDensity (r.apply i p) =
        damp (matchingSwap i) (balancedSign (positiveEndpoints i)) (r.up + r.down)
          (logDensity p) + v • balancedSign (positiveEndpoints i) + E ∧
      |v| ≤ (1 + 2 * β) * displacement p (r.apply i p) ∧
      rmsNorm E ≤ (6 * β) * displacement p (r.apply i p) := by
  let X := bathProfile i p
  let X' := bathProfile i (r.apply i p)
  let a := r.up + r.down
  let t := r.up - r.down
  let v := mean (normalizedCurrent X t a)
  let E : Vec := fun j => stepError X X' t a ((pairLabel i).symm j)
  let s := balancedSign (positiveEndpoints i)
  obtain ⟨hinjection, herror⟩ := norm_bath_stepError_le i r p hβ₀ (by linarith)
    (by rw [bathProfile_label]; exact fun k => hx (pairLabel i k))
    (by rw [bathProfile_label]; exact fun k => hx' (pairLabel i k))
  change ‖l2 (signed (fun _ : Fiber i => v))‖ ≤
    (1 / (1 - β)) * ‖l2 (fun k => X' k - X k)‖ at hinjection
  change ‖l2 (stepError X X' t a)‖ ≤
    (2 * (β / (1 - β)) + (β ^ 2 / (1 - β ^ 2)) / (1 - β)) *
      ‖l2 (fun k => X' k - X k)‖ at herror
  have hdisp : ‖l2 (fun k => X' k - X k)‖ / Real.sqrt 8 =
      displacement p (r.apply i p) := by
    change ‖l2 (fun k => bathProfile i (r.apply i p) k - bathProfile i p k)‖ / _ = _
    rw [bathProfile_label, bathProfile_label]
    rw [show ‖l2 (fun k => density (r.apply i p) (pairLabel i k) - density p (pairLabel i k))‖ =
      ‖l2 (density (r.apply i p) - density p)‖ from
      l2_comp (pairLabel i) (density (r.apply i p) - density p)]
    exact rmsNorm_density_sub p (r.apply i p)
  have hs : rmsNorm s = 1 := by
    apply (sq_eq_sq₀ (rmsNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [rmsNorm_sq, rmsInner_sign_self]
    norm_num
  refine ⟨v, E, ?_, ?_, ?_⟩
  · funext j
    obtain ⟨⟨b, y⟩, rfl⟩ := (pairLabel i).surjective j
    change logDensity (r.apply i p) (pairLabel i (b, y)) =
      logDensity p (pairLabel i (b, y)) - a *
        matchingProjection (matchingSwap i) s (logDensity p) (pairLabel i (b, y)) +
        v * s (pairLabel i (b, y)) + stepError X X' t a ((pairLabel i).symm (pairLabel i (b, y)))
    dsimp only [s]
    rw [matchingProjection_pair, pair_sign, Equiv.symm_apply_apply]
    simp_rw [← logDensity_pair]
    change centeredLog X' (b, y) = centeredLog X (b, y) -
      a * reducedPairPart (centeredLog X) (b, y) +
      v * (if b then 1 else -1) + stepError X X' t a (b, y)
    unfold stepError
    cases b <;> simp only [signed, Bool.false_eq_true, if_false, if_true] <;>
      dsimp only [v] <;> ring
  · have hv : (fun k => (v • s) (pairLabel i k)) = signed (fun _ : Fiber i => v) := by
      funext k
      obtain ⟨b, y⟩ := k
      change v * balancedSign (positiveEndpoints i) (pairLabel i (b, y)) = _
      rw [pair_sign]
      cases b <;> simp [signed]
    have hvnorm : rmsNorm (v • s) =
        ‖l2 (signed (fun _ : Fiber i => v))‖ / Real.sqrt 8 := by
      rw [rmsNorm, ← l2_comp (pairLabel i) (v • s), hv]
    rw [rmsNorm_smul, hs, mul_one] at hvnorm
    rw [hvnorm, ← hdisp, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ sqrt_eight_pos.le
    exact hinjection.trans (mul_le_mul_of_nonneg_right (reciprocal_bounds hβ₀ hβ).1 (norm_nonneg _))
  · rw [rmsNorm, ← l2_comp (pairLabel i) E, ← hdisp, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ sqrt_eight_pos.le
    simpa only [E, Equiv.symm_apply_apply] using
      herror.trans (mul_le_mul_of_nonneg_right (reciprocal_bounds hβ₀ hβ).2.2 (norm_nonneg _))

private def logSlope (β : ℝ) : ℝ := 3 / 2 + (27 / 2) * β

private def pathFactor (β : ℝ) : ℝ := 2 * ((1 + β) / (1 - β))

private theorem pathFactor_nonneg {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ 1 / 2) :
    0 ≤ pathFactor β := by
  unfold pathFactor
  exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))

private theorem bath_probe_step (i : Fin 3) (r : Rates) (p : State) {β B : ℝ}
    (h₀ : 0 ≤ β) (h₁ : β ≤ 1 / 2)
    (hx : ∀ j, |density p j| ≤ β) (hx' : ∀ j, |density (r.apply i p) j| ≤ β)
    (hB : ∀ z, Probe z → |rmsInner z (logDensity p)| ≤ B)
    (z : Vec) (hz : Probe z) :
    |rmsInner z (logDensity (r.apply i p))| ≤
      B + logSlope β * displacement p (r.apply i p) := by
  obtain ⟨v, E, hstep, hv, hE⟩ := bath_log_step i r p h₀ h₁ hx hx'
  let d := displacement p (r.apply i p)
  let s := balancedSign (positiveEndpoints i)
  let D := damp (matchingSwap i) s (r.up + r.down)
  have hD : Probe (D z) := probe_damp (matchingSwap i) (matchingSwap_involutive i)
    (matchingSwap_symm i) (positiveEndpoints i) (positiveEndpoints_card i)
    (matchingSign_odd i) (add_nonneg r.up_nonneg r.down_nonneg)
    (by linarith [r.up_le_one, r.down_le_one]) hz
  have hvs : |v * rmsInner z s| ≤ (3 / 2) * ((1 + 2 * β) * d) := by
    rw [abs_mul, mul_comm |v|]
    exact mul_le_mul (hz.1 s (matchingSign_mem i)) hv (abs_nonneg _) (by norm_num)
  have he : |rmsInner z E| ≤ (7 / 4) * ((6 * β) * d) :=
    (probe_abs_le z E hz).trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  change logDensity (r.apply i p) = D (logDensity p) + v • s + E at hstep
  have hd : rmsInner z (D (logDensity p)) = rmsInner (D z) (logDensity p) :=
    (damp_adjoint (matchingSwap i) (matchingSwap_symm i) s z
      (logDensity p) (r.up + r.down)).symm
  rw [hstep, map_add, map_add, map_smul, smul_eq_mul, hd]
  calc
    _ ≤ (|rmsInner (D z) (logDensity p)| + |v * rmsInner z s|) + |rmsInner z E| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (B + (3 / 2) * ((1 + 2 * β) * d)) + (7 / 4) * ((6 * β) * d) :=
      add_le_add (add_le_add (hB (D z) hD) hvs) he
    _ = _ := by change _ = B + logSlope β * d; unfold logSlope; ring

private def rmsLength {p : State} : Protocol p → ℝ
  | .stop => 0
  | .gate _ rest => rmsLength rest
  | .bath p i r _ _ rest => displacement p (r.apply i p) + rmsLength rest

private theorem rmsLength_nonneg {p : State} (t : Protocol p) : 0 ≤ rmsLength t := by
  induction t with
  | stop => exact le_rfl
  | gate _ _ ih => exact ih
  | bath p i r σ cert rest ih => exact add_nonneg (norm_nonneg _) ih

-- The unscaled current length controls the tube. The RMS length is
-- accumulated separately with the tighter, tube-dependent cost bound.
private theorem protocol_accumulate {p : State} (t : Protocol p) {β : ℝ}
    (h₀ : 0 ≤ β) (h₁ : β ≤ 1 / 2) :
    ∀ l B : ℝ, (∀ x, |p.mass x - (dimension (Fin 3))⁻¹| ≤ l) →
      l + t.length ≤ β / 8 →
      (∀ z, Probe z → |rmsInner z (logDensity p)| ≤ B) →
      (∀ j, |density t.final j| ≤ β) ∧
      rmsNorm (density t.final) ≤ rmsNorm (density p) + rmsLength t ∧
      (∀ z, Probe z → |rmsInner z (logDensity t.final)| ≤ B + logSlope β * rmsLength t) ∧
      rmsLength t ^ 2 ≤ pathFactor β * t.activity * t.entropy := by
  induction t with
  | stop =>
      intro l B hp hwin hB
      change l + 0 ≤ β / 8 at hwin
      refine ⟨density_tube _ hp (by linarith only [hwin]), ?_, ?_, ?_⟩
      · simp [Protocol.final, rmsLength]
      · simpa [Protocol.final, rmsLength] using hB
      · norm_num [Protocol.activity, Protocol.entropy, rmsLength]
  | @gate p e rest ih =>
      intro l B hp hwin hB
      let π := cubeEquiv.symm.permCongr e
      have hnorm : rmsNorm (density (permute e p)) = rmsNorm (density p) := by
        rw [density_permute]
        exact rmsNorm_eq_of_inner_eq (relabel_rmsInner π _ _)
      have hp' : ∀ x, |(permute e p).mass x - (dimension (Fin 3))⁻¹| ≤ l :=
        fun x => hp (e.symm x)
      have hB' (z : Vec) (hz : Probe z) :
          |rmsInner z (logDensity (permute e p))| ≤ B := by
        rw [logDensity_permute, relabel_adjoint]
        exact hB _ (probe_relabel π hz)
      simpa only [Protocol.final, Protocol.activity, Protocol.entropy, rmsLength, hnorm] using
        ih l B hp' hwin hB'
  | bath p i r σ cert rest ih =>
      intro l B hp hwin hB
      let d := displacement p (r.apply i p)
      let A := ∑ y, edgeActivity i r.up r.down p y
      let S := ∑ y, σ y
      have hrest := Protocol.cost_nonneg rest
      have hl₁ : l + bathLength i r p ≤ β / 8 := by
        change l + (bathLength i r p + rest.length) ≤ _ at hwin
        linarith only [hwin, hrest.2.2]
      have hl₀ : l ≤ β / 8 := by linarith only [hl₁, bathLength_nonneg i r p]
      have hp' := abs_to_uniform_after_bath i r p hp
      have htube := density_tube p hp hl₀
      have htube' := density_tube (r.apply i p) hp' hl₁
      have hscaled (x : Point (Fin 3)) :
          1 - β ≤ dimension (Fin 3) * p.mass x ∧ dimension (Fin 3) * p.mass x ≤ 1 + β := by
        have h := abs_le.mp (htube (cubeEquiv.symm x))
        simp only [density, Equiv.apply_symm_apply] at h
        rw [dimension_eight]
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
      have hd : d ^ 2 ≤ pathFactor β * A * S :=
        r.step_bound i h₀ (by linarith) p σ cert hscaled
      have hB' := bath_probe_step i r p h₀ h₁ htube htube' hB
      have hwin' : (l + bathLength i r p) + rest.length ≤ β / 8 := by
        simpa only [Protocol.length, add_assoc] using hwin
      obtain ⟨hfinal, hnorm, hprobe, hcost⟩ :=
        ih (l + bathLength i r p) (B + logSlope β * d) hp' hwin' hB'
      refine ⟨hfinal, ?_, ?_, ?_⟩
      · change rmsNorm (density rest.final) ≤ rmsNorm (density p) + (d + rmsLength rest)
        calc
          _ ≤ rmsNorm (density (r.apply i p)) + rmsLength rest := hnorm
          _ ≤ _ := by
            rw [← add_assoc]
            exact add_le_add_left (rmsNorm_density_step p (r.apply i p)) _
      · intro z hz
        change |rmsInner z (logDensity rest.final)| ≤ B + logSlope β * (d + rmsLength rest)
        simpa only [mul_add, ← add_assoc] using hprobe z hz
      · have hA : 0 ≤ A := Finset.sum_nonneg fun y _ =>
          activity_nonneg i r.up_nonneg r.down_nonneg p y
        have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => (cert y).1
        have hF := pathFactor_nonneg h₀ h₁
        change (d + rmsLength rest) ^ 2 ≤ pathFactor β * (A + rest.activity) * (S + rest.entropy)
        rw [mul_add (pathFactor β)]
        exact add_sq_bound (mul_nonneg hF hA) (mul_nonneg hF hrest.1) hS hrest.2.1 hd hcost

private theorem reconstruction (p : State) {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ 1 / 2)
    (h : ∀ j, |density p j| ≤ β) :
    rmsNorm (logDensity p - density p) ≤ (2 * β) * rmsNorm (density p) := by
  have hlog := norm_centeredLog_sub_le h₀ (by linarith : β < 1) (density p) h (density_sum p)
  rw [rmsNorm, rmsNorm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hlog.trans (mul_le_mul_of_nonneg_right (reciprocal_bounds h₀ h₁).2.1 (norm_nonneg _)))
    sqrt_eight_pos.le

private theorem uniform_branch (t : Protocol (uniform : State)) {β : ℝ}
    (h₀ : 0 ≤ β) (h₁ : β ≤ 1 / 2) (hlen : t.length ≤ β / 8) :
    (∀ z, Probe z → |rmsInner z (density t.final)| ≤ (3 / 2 + 17 * β) * rmsLength t) ∧
    rmsLength t ^ 2 ≤ pathFactor β * t.activity * t.entropy := by
  obtain ⟨htube, hnorm, hlog, hcost⟩ :=
    protocol_accumulate t h₀ h₁ 0 0 (by intro x; simp [uniform])
      (by simpa only [zero_add] using hlen)
      (by intro z _; simp [logDensity_uniform])
  have hnorm' : rmsNorm (density t.final) ≤ rmsLength t := by
    simpa [density_uniform, rmsNorm, l2] using hnorm
  refine ⟨fun z hz => ?_, hcost⟩
  have hr := (reconstruction t.final h₀ h₁ htube).trans
    (mul_le_mul_of_nonneg_left hnorm' (by positivity))
  have herr : |rmsInner z (logDensity t.final - density t.final)| ≤
      (7 / 4) * ((2 * β) * rmsLength t) :=
    (probe_abs_le z _ hz).trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  calc
    _ = |rmsInner z (logDensity t.final) - rmsInner z (logDensity t.final - density t.final)| := by
      rw [← map_sub, sub_sub_cancel]
    _ ≤ |rmsInner z (logDensity t.final)| + |rmsInner z (logDensity t.final - density t.final)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (rmsInner z (logDensity t.final)) (-(rmsInner z (logDensity t.final - density t.final)))
    _ ≤ (0 + logSlope β * rmsLength t) + (7 / 4) * ((2 * β) * rmsLength t) :=
      add_le_add (hlog z hz) herr
    _ = _ := by unfold logSlope; ring

private theorem coordinate_inner (i j : Fin 3) :
    rmsInner (coordinateSign i) (coordinateSign j) = if i = j then 1 else 0 := by
  rw [rmsInner_apply]
  change (∑ k, sign (cubeEquiv k i) * sign (cubeEquiv k j)) / 8 = _
  rw [cubeEquiv.sum_comp (fun x => sign (x i) * sign (x j)), sign_products, dimension_eight]
  by_cases h : i = j <;> norm_num [h]

private def readVector (ε : Fin 3 → ℝ) : Vec := ∑ i, ε i • coordinateSign i

private theorem readVector_inner (ε : Fin 3 → ℝ) (x : Vec) :
    rmsInner (readVector ε) x = ∑ i, ε i * rmsInner (coordinateSign i) x := by
  simp only [readVector, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem readVector_probe (ε : Fin 3 → ℝ) (hε : ∀ i, |ε i| = 1) :
    Probe (readVector ε) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [readVector_inner]
    calc
      _ ≤ ∑ i, |ε i * rmsInner (coordinateSign i) x| := Finset.abs_sum_le_sum_abs _ _
      _ = coordinateSupport x := by simp [abs_mul, hε, coordinateSupport]
      _ ≤ _ := coordinateSupport_le hx
  · have hi (i : Fin 3) : rmsInner (coordinateSign i) (readVector ε) = ε i := by
      rw [rmsInner_comm, readVector_inner]
      simp [coordinate_inner, mul_ite]
    have hεsq (i : Fin 3) : ε i * ε i = 1 := by
      have h := congrArg (fun v : ℝ => v ^ 2) (hε i)
      rw [sq_abs, one_pow, pow_two] at h
      exact h
    apply (sq_le_sq₀ (rmsNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [rmsNorm_sq, readVector_inner, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [hi, hεsq]
    norm_num

private theorem coordinate_contrast (p q : State) (i : Fin 3) :
    rmsInner (coordinateSign i) (density p - density q) = 2 * halfContrast p q i := by
  rw [rmsInner_apply, ← cubeEquiv.symm.sum_comp (fun j =>
    coordinateSign i j * (density p - density q) j)]
  unfold halfContrast
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [coordinateSign, density, Pi.sub_apply, Equiv.apply_symm_apply]
  ring

/-- The finite lower bound for three classical binary records. Each of the
three designated bits admits an actual deterministic readout of error at
most `(1 - m) / 2`. The two branches can use independent finite schedules
of shared-rate baths and arbitrary permutations. -/
private theorem sharp_three_record_cost (t₀ t₁ : Protocol (uniform : Law (Point (Fin 3))))
    {m : ℝ} (hm : 0 ≤ m)
    (hread : ∀ i : Fin 3, ∃ guess : Bool → Bool,
      readoutError t₀.final t₁.final i guess ≤ (1 - m) / 2)
    (hsmall : 8 * Real.sqrt (2 * productCost t₀ t₁) ≤ 1 / 2) :
    let C := productCost t₀ t₁
    let β := 8 * Real.sqrt (2 * C)
    36 * m ^ 2 ≤ 8 * C * ((1 + β) / (1 - β)) * (3 / 2 + 17 * β) ^ 2 := by
  let A := t₀.activity + t₁.activity
  let S := t₀.entropy + t₁.entropy
  let C := productCost t₀ t₁
  let β := 8 * Real.sqrt (2 * C)
  let M := 3 / 2 + 17 * β
  let L := rmsLength t₀ + rmsLength t₁
  change 36 * m ^ 2 ≤ 8 * C * ((1 + β) / (1 - β)) * M ^ 2
  have h₀ := Protocol.cost_nonneg t₀
  have h₁ := Protocol.cost_nonneg t₁
  have hβ₀ : 0 ≤ β := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hβ : β ≤ 1 / 2 := hsmall
  have hM : 0 ≤ M := by dsimp only [M]; linarith only [hβ₀]
  have hA : 0 ≤ A := add_nonneg h₀.1 h₁.1
  have hAS : (A / 2) * S = 2 * C := by
    change (A / 2) * S = 2 * ((A / 2) * (S / 2))
    ring
  have hlen (t : Protocol (uniform : State)) (ha : t.activity ≤ A) (hs : t.entropy ≤ S) :
      t.length ≤ β / 8 := by
    have hsq : t.length ^ 2 ≤ 2 * C := by
      calc
        _ ≤ (t.activity / 2) * t.entropy := Protocol.length_sq t
        _ ≤ (A / 2) * S := mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num))
          hs (Protocol.cost_nonneg t).2.1 (div_nonneg hA (by norm_num))
        _ = _ := hAS
    have hwidth : β / 8 = Real.sqrt (2 * C) := by dsimp only [β]; ring
    rw [hwidth]
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨hb₀, hc₀⟩ := uniform_branch t₀ hβ₀ hβ
    (hlen t₀ (le_add_of_nonneg_right h₁.1) (le_add_of_nonneg_right h₁.2.1))
  obtain ⟨hb₁, hc₁⟩ := uniform_branch t₁ hβ₀ hβ
    (hlen t₁ (le_add_of_nonneg_left h₀.1) (le_add_of_nonneg_left h₀.2.1))
  have hL : L ^ 2 ≤ 8 * C * ((1 + β) / (1 - β)) := by
    have hF := pathFactor_nonneg hβ₀ hβ
    have hsum : L ^ 2 ≤ (pathFactor β * t₀.activity + pathFactor β * t₁.activity) * S :=
      add_sq_bound (mul_nonneg hF h₀.1) (mul_nonneg hF h₁.1) h₀.2.1 h₁.2.1 hc₀ hc₁
    refine hsum.trans_eq ?_
    rw [← mul_add]
    change pathFactor β * A * S = _
    have hprod : A * S = 4 * C := by nlinarith only [hAS]
    rw [mul_assoc, hprod, pathFactor]
    ring
  let Δ := density t₀.final - density t₁.final
  let ε (i : Fin 3) : ℝ := if 0 ≤ rmsInner (coordinateSign i) Δ then 1 else -1
  have hε (i : Fin 3) : |ε i| = 1 := by unfold ε; split <;> norm_num
  have halign (i : Fin 3) :
      ε i * rmsInner (coordinateSign i) Δ = |rmsInner (coordinateSign i) Δ| := by
    unfold ε
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hrec (i : Fin 3) : 2 * m ≤ |rmsInner (coordinateSign i) Δ| := by
    obtain ⟨guess, hg⟩ := hread i
    have h := margin_of_readout t₀.final t₁.final i guess hg
    change 2 * m ≤ |rmsInner (coordinateSign i) (density t₀.final - density t₁.final)|
    rw [coordinate_contrast, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  let z := readVector ε
  have hz : Probe z := readVector_probe ε hε
  have hlinear : 6 * m ≤ M * L := by
    calc
      _ = ∑ _i : Fin 3, 2 * m := by simp <;> ring
      _ ≤ ∑ i, |rmsInner (coordinateSign i) Δ| := Finset.sum_le_sum fun i _ => hrec i
      _ = rmsInner z Δ := by rw [readVector_inner]; simp only [halign]
      _ ≤ |rmsInner z (density t₀.final)| + |rmsInner z (density t₁.final)| := by
        change rmsInner z (density t₀.final - density t₁.final) ≤ _
        rw [map_sub]
        linarith only [le_abs_self (rmsInner z (density t₀.final)),
          neg_le_abs (rmsInner z (density t₁.final))]
      _ ≤ M * rmsLength t₀ + M * rmsLength t₁ := add_le_add (hb₀ z hz) (hb₁ z hz)
      _ = _ := (mul_add _ _ _).symm
  have hL₀ : 0 ≤ L := add_nonneg (rmsLength_nonneg t₀) (rmsLength_nonneg t₁)
  have hsq := (sq_le_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hm)
    (mul_nonneg hM hL₀)).mpr hlinear
  calc
    _ = (6 * m) ^ 2 := by ring
    _ ≤ (M * L) ^ 2 := hsq
    _ = L ^ 2 * M ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (sq_nonneg M)

end

end D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording

open TwoRegister (Law)

open private three_record_majority_log_witness three_record_majority_log_cost_ratio_tendsto from
  D5.S3.Quantum.Information.RecordWriting.ThreeRecordBathDisplacement

noncomputable section
open private Protocol.cost_nonneg from D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording

private abbrev ThreeBitProtocol := Protocol (uniform : Law (Point (Fin 3)))

private def allThreeReadable (m : ℝ) (t₀ t₁ : ThreeBitProtocol) : Prop :=
  ∀ i : Fin 3, ∃ guess, readoutError t₀.final t₁.final i guess ≤ (1 - m) / 2

private def costsAt (m : ℝ) : Set ℝ :=
  {c | ∃ t₀ t₁ : ThreeBitProtocol, allThreeReadable m t₀ t₁ ∧ c = productCost t₀ t₁}

/-- Optimal product of branch-averaged bath activity and certified charge for three records. -/
noncomputable def threeRecordInfimum (m : ℝ) : ℝ := sInf (costsAt m)

private noncomputable def bathTube (c : ℝ) : ℝ := 8 * Real.sqrt (2 * c)

private def lowerMultiplier (b : ℝ) : ℝ := 8 * ((1 + b) / (1 - b)) * (3 / 2 + 17 * b) ^ 2

private theorem costsAt_bddBelow (m : ℝ) : BddBelow (costsAt m) := by
  refine ⟨0, ?_⟩
  rintro c ⟨t₀, t₁, _, rfl⟩
  exact mul_nonneg
    (div_nonneg (add_nonneg (Protocol.cost_nonneg t₀).1 (Protocol.cost_nonneg t₁).1) (by norm_num))
    (div_nonneg (add_nonneg (Protocol.cost_nonneg t₀).2.1 (Protocol.cost_nonneg t₁).2.1) (by norm_num))

private theorem logCost_mem {m : ℝ} (hm : 0 < m) (hm' : m < 1 / 2) :
    (2 * m / 4) * Real.log ((1 + 2 * m) / (1 - 2 * m)) ∈ costsAt m := by
  obtain ⟨t₀, t₁, h, hread⟩ := three_record_majority_log_witness hm hm'
  exact ⟨t₀, t₁, fun i => ⟨fun b => !b, (hread i).2.2.1.le⟩, h.symm⟩

private theorem sharp_limit_from_finite_bound
    (finiteBound : ∀ (m : ℝ) (t₀ t₁ : ThreeBitProtocol), 0 ≤ m → allThreeReadable m t₀ t₁ →
      bathTube (productCost t₀ t₁) ≤ 1 / 2 →
      36 * m ^ 2 ≤ lowerMultiplier (bathTube (productCost t₀ t₁)) * productCost t₀ t₁) :
    Tendsto (fun m : ℝ => threeRecordInfimum m / m ^ 2) (𝓝[>] 0) (𝓝 2) := by
  have hpos : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  have hhalf : ∀ᶠ m : ℝ in 𝓝[>] 0, m < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  apply tendsto_order.2
  constructor
  · intro a ha
    let k := (max a 0 + 2) / 2
    have hma : max a 0 < 2 := max_lt ha (by norm_num)
    have hk : 0 < k := by dsimp [k]; linarith [le_max_right a (0 : ℝ)]
    have hak : a < k := by dsimp [k]; linarith [le_max_left a (0 : ℝ)]
    have hk₂ : k < 2 := by dsimp [k]; linarith
    have hcontinuous : ContinuousAt lowerMultiplier 0 := by
      unfold lowerMultiplier
      fun_prop (disch := norm_num)
    have hval : lowerMultiplier 0 = 18 := by norm_num [lowerMultiplier]
    have hlocal : ∀ᶠ b in 𝓝 (0 : ℝ), lowerMultiplier b < 36 / k := by
      apply (tendsto_order.1 hcontinuous).2
      rw [hval]
      exact (lt_div_iff₀ hk).mpr (by linarith)
    obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hlocal
    have hlim : ∀ᶠ m : ℝ in 𝓝[>] 0, m < min (δ / 16) (1 / 32) :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min (by positivity) (by norm_num)))
    filter_upwards [hpos, hhalf, hlim] with m hm hmhalf hmδ
    have hmsq : 0 < m ^ 2 := sq_pos_of_pos hm
    suffices hopt : k * m ^ 2 ≤ threeRecordInfimum m by
      exact (lt_div_iff₀ hmsq).mpr ((mul_lt_mul_of_pos_right hak hmsq).trans_le hopt)
    apply le_csInf ⟨_, logCost_mem hm hmhalf⟩
    rintro c ⟨t₀, t₁, hread, rfl⟩
    let C := productCost t₀ t₁
    have hC : 0 ≤ C := mul_nonneg
      (div_nonneg (add_nonneg (Protocol.cost_nonneg t₀).1 (Protocol.cost_nonneg t₁).1) (by norm_num))
      (div_nonneg (add_nonneg (Protocol.cost_nonneg t₀).2.1 (Protocol.cost_nonneg t₁).2.1) (by norm_num))
    by_contra! hsmall
    have hβ : bathTube C ≤ 16 * m := by
      have hs : Real.sqrt (2 * C) ≤ 2 * m := Real.sqrt_le_iff.2
        ⟨by positivity, by nlinarith [mul_lt_mul_of_pos_right hk₂ hmsq]⟩
      unfold bathTube
      linarith
    have hbnon : 0 ≤ bathTube C := by unfold bathTube; positivity
    have hβhalf : bathTube C ≤ 1 / 2 := by linarith [(lt_min_iff.mp hmδ).2]
    have hβδ : dist (bathTube C) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hbnon]
      linarith [(lt_min_iff.mp hmδ).1]
    have hmul := hδbound hβδ
    have hstrict : lowerMultiplier (bathTube C) * C < 36 * m ^ 2 := by
      calc
        _ ≤ (36 / k) * C := mul_le_mul_of_nonneg_right hmul.le hC
        _ < (36 / k) * (k * m ^ 2) := mul_lt_mul_of_pos_left hsmall (by positivity)
        _ = _ := by field_simp [hk.ne']
    exact (not_lt_of_ge (finiteBound m t₀ t₁ hm.le hread hβhalf)) hstrict
  · intro a ha
    have hupper := (tendsto_order.1 three_record_majority_log_cost_ratio_tendsto).2 a ha
    filter_upwards [hpos, hhalf, hupper] with m hm hmhalf htest
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (csInf_le (costsAt_bddBelow m) (logCost_mem hm hmhalf)) (sq_nonneg m)) htest

/-- The optimal product cost per squared record contrast tends to two,
with arbitrary finite shared-rate bath schedules and joint permutations. -/
theorem three_record_cost_ratio_tendsto :
    Tendsto (fun m : ℝ => threeRecordInfimum m / m ^ 2) (𝓝[>] 0) (𝓝 2) := by
  apply sharp_limit_from_finite_bound
  intro m t₀ t₁ hm hread hsmall
  have h := SharpThreeRecordCost.sharp_three_record_cost t₀ t₁ hm hread hsmall
  let C := productCost t₀ t₁
  let β := bathTube C
  change 36 * m ^ 2 ≤ 8 * C * ((1 + β) / (1 - β)) * (3 / 2 + 17 * β) ^ 2 at h
  change 36 * m ^ 2 ≤ lowerMultiplier β * C
  unfold lowerMultiplier
  convert h using 1 <;> ring

end

end D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording

#print axioms D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording.three_record_cost_ratio_tendsto
