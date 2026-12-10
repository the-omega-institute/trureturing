/- GID: D5/S3/HilbertOperators/TransportedResidualGram
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/TransportedResidualGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weak isometric cocycles recover the full chronological record Gram through transported residuals. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace D5.S3.HilbertOperators.TransportedResidualGram

universe u

/-- Ordered evolution, its weak limit, and the limiting chronological records. -/
public structure Problem where
  H : Type u
  K : Type u
  [addH : NormedAddCommGroup H]
  [addK : NormedAddCommGroup K]
  [innerH : InnerProductSpace ℂ H]
  [innerK : InnerProductSpace ℂ K]
  U : ℕ → ℝ → ℝ → H →L[ℂ] H
  V : ℝ → ℝ → H →L[ℂ] H
  R : ℝ → ℝ → H →L[ℂ] K

attribute [instance] Problem.addH Problem.addK Problem.innerH Problem.innerK

/-- Ordered source and target, a common terminal time and a source vector. -/
public abbrev IntervalInput (p : Problem.{u}) :=
  ℝ × ℝ × p.H

/-- The residual transported to the common terminal time. -/
private def residual (p : Problem.{u}) (n : ℕ) (b t s : ℝ) (x : p.H) : p.H :=
  p.U n b s x - p.U n b t (p.V t s x)

/-- Pair two section residuals at a common terminal time. -/
@[expose] public def readout (p : Problem.{u})
    (q : ℕ × ℝ × IntervalInput p × IntervalInput p) : ℂ :=
  let (n,b,(s,t,x),(r,v,y)) := q
  ⟪p.U n b s x - p.U n b t (p.V t s x),
    p.U n b r y - p.U n b v (p.V v r y)⟫_ℂ

private def history (p : Problem.{u}) (b t : ℝ) (x : p.H) :
    WithLp 2 (p.H × p.K) :=
  WithLp.toLp 2 (p.V b t x, p.R b t x)

private theorem history_pair_same (p : Problem.{u})
    (balance : ∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖^2 + ‖p.R t s x‖^2 = ‖x‖^2)
    {b t : ℝ} (htb : t ≤ b) (x y : p.H) :
    ⟪history p b t x, history p b t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let f : p.H →ₗᵢ[ℂ] WithLp 2 (p.H × p.K) :=
    { toFun := history p b t
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        simp [history, map_add]
      map_smul' := by
        intro a x
        apply WithLp.ofLp_injective 2
        simp [history, map_smul]
      norm_map' := by
        intro z
        have hnorm : ‖history p b t z‖^2 = ‖z‖^2 := by
          simpa [history, WithLp.prod_norm_sq_eq_of_L2] using balance t b htb z
        change ‖history p b t z‖ = ‖z‖
        nlinarith [norm_nonneg (history p b t z), norm_nonneg z] }
  exact f.inner_map_map x y

private theorem history_restart (p : Problem.{u})
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.R t s x =
      p.R r s x + p.R t r (p.V r s x))
    {b s t : ℝ} (hst : s ≤ t) (htb : t ≤ b) (x : p.H) :
    history p b s x = history p b t (p.V t s x) + WithLp.toLp 2 (0, p.R t s x) := by
  apply WithLp.ofLp_injective 2
  simp [history, cocycle s t b hst htb, restart s t b hst htb, add_comm]

private theorem history_pair_ordered (p : Problem.{u})
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.R t s x =
      p.R r s x + p.R t r (p.V r s x))
    (balance : ∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖^2 + ‖p.R t s x‖^2 = ‖x‖^2)
    (disjoint : ∀ s t r v, s ≤ t → t ≤ r → r ≤ v → ∀ x y,
      ⟪p.R t s x, p.R v r y⟫_ℂ = 0)
    {b s t : ℝ} (hst : s ≤ t) (htb : t ≤ b) (x y : p.H) :
    ⟪history p b t x, history p b s y⟫_ℂ = ⟪x, p.V t s y⟫_ℂ := by
  rw [history_restart p cocycle restart hst htb y, inner_add_right,
    history_pair_same p balance htb]
  have hz : ⟪p.R b t x, p.R t s y⟫_ℂ = 0 := by
    rw [← inner_conj_symm, disjoint s t t b hst le_rfl htb y x]
    simp
  simp [history, hz]

private theorem history_gram (p : Problem.{u})
    (section_comp : ∀ n s r t, s ≤ r → r ≤ t → ∀ x,
      p.U n t r (p.U n r s x) = p.U n t s x)
    (section_iso : ∀ n s t, s ≤ t → ∀ x y,
      ⟪p.U n t s x, p.U n t s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (weak_limit : ∀ s t, s ≤ t → ∀ x y,
      Tendsto (fun n => ⟪x,p.U n t s y⟫_ℂ) atTop (𝓝 ⟪x,p.V t s y⟫_ℂ))
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.R t s x =
      p.R r s x + p.R t r (p.V r s x))
    (balance : ∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖^2 + ‖p.R t s x‖^2 = ‖x‖^2)
    (disjoint : ∀ s t r v, s ≤ t → t ≤ r → r ≤ v → ∀ x y,
      ⟪p.R t s x,p.R v r y⟫_ℂ = 0)
    {b s t : ℝ} (hsb : s ≤ b) (htb : t ≤ b) (x y : p.H) :
    Tendsto (fun n => ⟪p.U n b t x,p.U n b s y⟫_ℂ) atTop
      (𝓝 ⟪history p b t x,history p b s y⟫_ℂ) := by
  rcases le_total s t with hst | hts
  · rw [history_pair_ordered p cocycle restart balance disjoint hst htb]
    convert weak_limit s t hst x y using 1
    funext n
    rw [← section_comp n s t b hst htb, section_iso n t b htb]
  · have h : Tendsto (fun n => ⟪p.U n b s y,p.U n b t x⟫_ℂ) atTop
        (𝓝 ⟪history p b s y,history p b t x⟫_ℂ) := by
      rw [history_pair_ordered p cocycle restart balance disjoint hts hsb]
      convert weak_limit t s hts y x using 1
      funext n
      rw [← section_comp n t s b hts hsb, section_iso n s b hsb]
    simpa only [Function.comp_def, inner_conj_symm] using
      ((RCLike.continuous_conj (K := ℂ)).continuousAt.tendsto.comp h)

private theorem residual_pair (p : Problem.{u})
    (cocycle : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x)
    (restart : ∀ s r t, s ≤ r → r ≤ t → ∀ x, p.R t s x =
      p.R r s x + p.R t r (p.V r s x))
    (gram : ∀ b s t, s ≤ b → t ≤ b → ∀ x y,
      Tendsto (fun n => ⟪p.U n b t x,p.U n b s y⟫_ℂ) atTop
        (𝓝 ⟪history p b t x,history p b s y⟫_ℂ))
    {b s t r v : ℝ} (hst : s ≤ t) (htb : t ≤ b) (hrv : r ≤ v) (hvb : v ≤ b)
    (x y : p.H) : Tendsto (fun n => ⟪residual p n b t s x,residual p n b v r y⟫_ℂ)
      atTop (𝓝 ⟪p.R t s x,p.R v r y⟫_ℂ) := by
  have h1 := gram b r s (hrv.trans hvb) (hst.trans htb) x y
  have h2 := gram b v s hvb (hst.trans htb) x (p.V v r y)
  have h3 := gram b r t (hrv.trans hvb) htb (p.V t s x) y
  have h4 := gram b v t hvb htb (p.V t s x) (p.V v r y)
  have h := ((h1.sub h2).sub h3).add h4
  have hf : (fun n => ⟪residual p n b t s x,residual p n b v r y⟫_ℂ) =
      fun n => ⟪p.U n b s x,p.U n b r y⟫_ℂ -
        ⟪p.U n b s x,p.U n b v (p.V v r y)⟫_ℂ -
        ⟪p.U n b t (p.V t s x),p.U n b r y⟫_ℂ +
        ⟪p.U n b t (p.V t s x),p.U n b v (p.V v r y)⟫_ℂ := by
    funext n
    simp only [residual, inner_sub_left, inner_sub_right]
    ring
  have ht : ⟪history p b s x,history p b r y⟫_ℂ -
      ⟪history p b s x,history p b v (p.V v r y)⟫_ℂ -
      ⟪history p b t (p.V t s x),history p b r y⟫_ℂ +
      ⟪history p b t (p.V t s x),history p b v (p.V v r y)⟫_ℂ =
      ⟪p.R t s x,p.R v r y⟫_ℂ := by
    calc
      _ = ⟪history p b s x - history p b t (p.V t s x),
        history p b r y - history p b v (p.V v r y)⟫_ℂ := by
          simp only [inner_sub_left, inner_sub_right]
          ring
      _ = _ := by
        rw [history_restart p cocycle restart hst htb x,
          history_restart p cocycle restart hrv hvb y]
        simp
  rw [hf, ← ht]
  exact h

/-- The residual Gram captures all overlaps of time intervals. It also has
exact chronological restart and weak limit zero. Disjoint interval residuals
are asymptotically orthogonal. -/
public theorem transported_residual_gram :
    ∀ p : Problem.{u},
      let observe : (ℕ × ℝ × IntervalInput p × IntervalInput p) → ℂ := readout p
      (∀ n s r t, s ≤ r → r ≤ t → ∀ x,
        p.U n t r (p.U n r s x) = p.U n t s x) →
      (∀ n s t, s ≤ t → ∀ x y, ⟪p.U n t s x,p.U n t s y⟫_ℂ = ⟪x,y⟫_ℂ) →
      (∀ s t, s ≤ t → ∀ x y,
        Tendsto (fun n => ⟪x,p.U n t s y⟫_ℂ) atTop (𝓝 ⟪x,p.V t s y⟫_ℂ)) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x, p.R t s x =
        p.R r s x + p.R t r (p.V r s x)) →
      (∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖^2 + ‖p.R t s x‖^2 = ‖x‖^2) →
      (∀ s t r v, s ≤ t → t ≤ r → r ≤ v → ∀ x y,
        ⟪p.R t s x,p.R v r y⟫_ℂ = 0) →
      (∀ b s t, s ≤ b → t ≤ b → ∀ x y,
        Tendsto (fun n => ⟪p.U n b t x,p.U n b s y⟫_ℂ) atTop
          (𝓝 (⟪p.V b t x,p.V b s y⟫_ℂ + ⟪p.R b t x,p.R b s y⟫_ℂ))) ∧
      (∀ b s t r v, s ≤ t → t ≤ b → r ≤ v → v ≤ b → ∀ x y,
        Tendsto (fun n => observe (n,b,(s,t,x),(r,v,y))) atTop
          (𝓝 ⟪p.R t s x,p.R v r y⟫_ℂ)) ∧
      (∀ b s t, s ≤ t → t ≤ b → ∀ x y,
        Tendsto (fun n => ⟪y,p.U n b s x - p.U n b t (p.V t s x)⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ n b s r t, s ≤ r → r ≤ t → t ≤ b → ∀ x,
        p.U n b s x - p.U n b t (p.V t s x) =
          (p.U n b s x - p.U n b r (p.V r s x)) +
          (p.U n b r (p.V r s x) - p.U n b t (p.V t r (p.V r s x)))) ∧
      (∀ b s t r v, s ≤ t → t ≤ r → r ≤ v → v ≤ b → ∀ x y,
        Tendsto (fun n => observe (n,b,(s,t,x),(r,v,y))) atTop (𝓝 0)) := by
  intro p observe hu hi hw hc hr hb hd
  dsimp only [observe, readout]
  have hg := @history_gram p hu hi hw hc hr hb hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b s t hsb htb x y
    simpa [history] using hg hsb htb x y
  · intro b s t r v hst htb hrv hvb x y
    exact residual_pair p hc hr (fun _ _ _ => hg) hst htb hrv hvb x y
  · intro b s t hst htb x y
    have h := (hw s b (hst.trans htb) y x).sub (hw t b htb y (p.V t s x))
    simpa only [inner_sub_right, hc s t b hst htb, sub_self] using h
  · intro n b s r t hsr hrt _ x
    rw [hc s r t hsr hrt]
    abel
  · intro b s t r v hst htr hrv hvb x y
    simpa only [residual, hd s t r v hst htr hrv x y] using
      residual_pair p hc hr (fun _ _ _ => hg) hst (htr.trans (hrv.trans hvb)) hrv hvb x y

end D5.S3.HilbertOperators.TransportedResidualGram
